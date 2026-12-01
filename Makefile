.PHONY: all app test test-proofs spec-graph test-gui run docs release

all: app

app:
	bash SRC/TOOLS/build.sh

test: app test-proofs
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
	xcrun clang -fobjc-arc -O2 -Wall -Wextra -Wno-unused-parameter -framework Cocoa -framework UniformTypeIdentifiers -framework PDFKit -lz SRC/NATIVE/ControllerTests.m tmp/beta/App-under-test.o SRC/NATIVE/Bridge.m SRC/NATIVE/Layout.m SRC/NATIVE/Features.m SRC/NATIVE/Interchange.m SRC/NATIVE/Office.m SRC/NATIVE/Smoke.m -o tmp/beta/controller-tests
	tmp/beta/controller-tests "$(CURDIR)/.lake/build/bin/leanwriteCore"

test-proofs:
	python3 SRC/TEST/dependency_graph.py
	python3 SRC/TOOLS/check_proofs.py

spec-graph:
	python3 SRC/TOOLS/spec_dependencies.py

test-gui: app
	dist/LeanWrite.app/Contents/MacOS/LeanWrite --smoke-test "$(CURDIR)/tmp/native-smoke"

run: app
	open dist/LeanWrite.app

docs:
	mkdir -p tmp/latex
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=tmp/latex SRC/DOC/answers.tex
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=tmp/latex SRC/DOC/LeanWrite.tex
	cp tmp/latex/answers.pdf answers.pdf
	cp tmp/latex/LeanWrite.pdf LeanWrite.pdf

release:
	bash SRC/TOOLS/release.sh
