.PHONY: all app test test-proofs spec-graph test-gui run docs release portable test-portable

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

spec-graph:
	python3 SRC/TOOLS/spec_dependencies.py

test-gui: app
	dist/LeanWrite.app/Contents/MacOS/LeanWrite --smoke-test "$(CURDIR)/tmp/native-smoke"

run: app
	open dist/LeanWrite.app

docs:
	mkdir -p tmp/latex
	if [ -f SRC/DOC/answers.tex ]; then latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=tmp/latex SRC/DOC/answers.tex && cp tmp/latex/answers.pdf answers.pdf; fi
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=tmp/latex SRC/DOC/LeanWrite.tex
	cp tmp/latex/LeanWrite.pdf LeanWrite.pdf

# The Linux and Windows front end (Qt 6). It also builds on a Mac for checking.
# Point QT_PREFIX at a Qt 6 installation if CMake does not find one by itself.
QT_PREFIX ?= $(HOME)/Qt/6.8.3/macos
portable:
	bash SRC/TOOLS/lake.sh build leanwriteCore
	cmake -S SRC/PORTABLE -B tmp/portable -DCMAKE_BUILD_TYPE=Release -DCMAKE_PREFIX_PATH="$(QT_PREFIX)"
	cmake --build tmp/portable
	cp .lake/build/bin/leanwriteCore tmp/portable/

test-portable: portable
	QT_QPA_PLATFORM=offscreen tmp/portable/leanwrite --smoke-test "$(CURDIR)/tmp/portable-smoke"

release:
	bash SRC/TOOLS/release.sh
