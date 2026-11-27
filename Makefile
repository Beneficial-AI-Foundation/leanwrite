.PHONY: all app test test-proofs test-gui run docs release

all: app

app:
	bash scripts/build.sh

test: app test-proofs
	.lake/build/bin/leanwriteTests
	python3 tests/integration.py
	python3 tests/extended.py
	python3 tests/interchange.py
	python3 tests/rename.py
	xcrun clang -fobjc-arc -O2 -Wall -Wextra -framework Cocoa native/HeadlessTests.m native/Bridge.m -o tmp/native-tests
	tmp/native-tests "$(CURDIR)/.lake/build/bin/leanwriteCore" "$(CURDIR)/tmp/native-tests-output"

	xcrun clang -fobjc-arc -O2 -Wall -Wextra -framework Cocoa -framework PDFKit -lz native/ExtendedTests.m native/Bridge.m native/Layout.m native/Interchange.m -o tmp/extended-tests
	tmp/extended-tests "$(CURDIR)/.lake/build/bin/leanwriteCore" "$(CURDIR)/tmp/phase-work/native"
	python3 tests/odt_package.py

	mkdir -p tmp/beta
	xcrun clang -fobjc-arc -O2 -Wall -Wextra -Wno-unused-parameter -Dmain=LWDesktopMain -c native/App.m -o tmp/beta/App-under-test.o
	xcrun clang -fobjc-arc -O2 -Wall -Wextra -Wno-unused-parameter -framework Cocoa -framework UniformTypeIdentifiers -framework PDFKit -lz native/ControllerTests.m tmp/beta/App-under-test.o native/Bridge.m native/Layout.m native/Features.m native/Interchange.m native/Office.m native/Smoke.m -o tmp/beta/controller-tests
	tmp/beta/controller-tests "$(CURDIR)/.lake/build/bin/leanwriteCore"

test-proofs:
	python3 scripts/check_proofs.py

test-gui: app
	dist/LeanWrite.app/Contents/MacOS/LeanWrite --smoke-test "$(CURDIR)/tmp/native-smoke"

run: app
	open dist/LeanWrite.app

docs:
	mkdir -p tmp/latex
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=tmp/latex answers.tex
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=tmp/latex LeanWrite.tex
	cp tmp/latex/answers.pdf answers.pdf
	cp tmp/latex/LeanWrite.pdf LeanWrite.pdf

release:
	bash scripts/release.sh
