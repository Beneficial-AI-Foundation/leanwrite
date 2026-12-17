.PHONY: all app test test-proofs spec-graph test-gui run docs release

all: app

app:
	bash SRC/TOOLS/build.sh

test: app test-proofs
	mkdir -p tmp/phase-work/native tmp/native-tests-output tmp/beta
	bash SRC/TOOLS/lake.sh build leanwriteTests
	.lake/build/bin/leanwriteTests
	python3 SRC/TEST/integration.py
	python3 SRC/TEST/extended.py
	python3 SRC/TEST/interchange.py
	python3 SRC/TEST/rename.py
	xcrun clang -fobjc-arc -O2 -Wall -Wextra -framework Cocoa SRC/NATIVE/HeadlessTests.m SRC/NATIVE/Bridge.m -o tmp/native-tests
	tmp/native-tests "$(CURDIR)/.lake/build/bin/leanwriteCore" "$(CURDIR)/tmp/native-tests-output"

	xcrun clang -fobjc-arc -O2 -Wall -Wextra -framework Cocoa -framework PDFKit -lz SRC/NATIVE/ExtendedTests.m SRC/NATIVE/Bridge.m SRC/NATIVE/Layout.m SRC/NATIVE/Interchange.m -o tmp/extended-tests
	tmp/extended-tests "$(CURDIR)/.lake/build/bin/leanwriteCore" "$(CURDIR)/tmp/phase-work/native"
	python3 SRC/TEST/odt_package.py

	mkdir -p tmp/beta
	xcrun clang -fobjc-arc -O2 -Wall -Wextra -Wno-unused-parameter -Dmain=LWDesktopMain -c SRC/NATIVE/App.m -o tmp/beta/App-under-test.o
	xcrun clang -fobjc-arc -O2 -Wall -Wextra -Wno-unused-parameter -framework Cocoa -framework UniformTypeIdentifiers -framework PDFKit -lz SRC/NATIVE/ControllerTests.m tmp/beta/App-under-test.o SRC/NATIVE/Bridge.m SRC/NATIVE/Layout.m SRC/NATIVE/Features.m SRC/NATIVE/Interface.m SRC/NATIVE/Interchange.m SRC/NATIVE/Office.m SRC/NATIVE/Smoke.m -o tmp/beta/controller-tests
	tmp/beta/controller-tests "$(CURDIR)/.lake/build/bin/leanwriteCore"
	python3 SRC/TOOLS/check_links.py

test-proofs:
	python3 SRC/TEST/dependency_graph.py
	python3 SRC/TOOLS/check_proofs.py
	python3 SRC/TOOLS/specs_csv.py --check
	python3 SRC/TOOLS/check_reads.py
	python3 SRC/TOOLS/challenge.py --check
	python3 SRC/TOOLS/version.py --check

spec-graph:
	python3 SRC/TOOLS/spec_dependencies.py

LEANWRITE_DIST ?= dist
export LEANWRITE_DIST
test-gui: app
	$(LEANWRITE_DIST)/LeanWrite.app/Contents/MacOS/LeanWrite --smoke-test "$(CURDIR)/tmp/native-smoke"

run: app
	open $(LEANWRITE_DIST)/LeanWrite.app

docs:
	mkdir -p tmp/latex
	if [ -f SRC/DOC/answers.tex ]; then latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=tmp/latex SRC/DOC/answers.tex && cp tmp/latex/answers.pdf answers.pdf; fi
	if [ -f SRC/DOC/LeanWrite.tex ]; then latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=tmp/latex SRC/DOC/LeanWrite.tex && cp tmp/latex/LeanWrite.pdf SRC/DOC/LeanWrite.pdf; fi
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=tmp/latex SRC/DOC/UserGuide.tex
	cp tmp/latex/UserGuide.pdf SRC/DOC/UserGuide.pdf

release:
	bash SRC/TOOLS/release.sh
