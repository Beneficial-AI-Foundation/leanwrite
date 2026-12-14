import LeanWrite.State

/-!
# The built-in spelling checker

Pure helpers: none of them holds or changes the state. The checker runs inside
the Lean engine, so checking spelling sends no text to any other program.

The word list (`Dictionary`) is system configuration held in the state, like
the font list. The adapter supplies it once when a document window starts.

How a word is judged:

1. The document is cut into words: runs of letters, digits and apostrophes.
2. A word is accepted without lookup if it is a single character, or contains
   a digit or a non-English letter (the checker is for English only).
3. Otherwise it is accepted if it is in the list as written. A word written
   with capital letters is also accepted if its lower-case or capitalised
   form is listed, so "The" and "LONDON" pass but "london" does not.
4. A possessive ("cat's", "cats'") is accepted if the word without the
   ending is. Plurals, past tenses and contractions must be in the list.
-/
namespace LeanWrite

/-- Words recognised whatever word list is supplied. -/
def extraWords : List String := ["leanwrite"]

def isApostrophe (c : Char) : Bool := c == '\'' || c == '’'

/-- Punctuation and symbols outside ASCII that end a word. -/
def wordBreakers : List Char :=
  ['–', '—', '“', '”', '‘', '…', '«', '»', '¡', '¿', '·', '•', ' ', '￼', ' ', ' ']

def isWordChar (c : Char) : Bool :=
  c.isAlphanum || isApostrophe c || (c.toNat ≥ 128 && !wordBreakers.contains c)

def capitalize (w : String) : String :=
  match w.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toUpper :: cs)

/-- Is this word in the list? Capital letters may be added to a listed word
(start of a sentence, a heading in capitals) but not removed from one. -/
def inDictionary (d : Dictionary) (w : String) : Bool :=
  let l := w.toLower
  d.contains w || extraWords.contains l ||
    (w != l && (d.contains l || d.contains (capitalize l)))

/-- The words this word could be the possessive of. -/
def stems (w : String) : List String :=
  let cs := w.toList
  let strip (suffix : String) (keep : Nat) : List String :=
    if w.endsWith suffix && w.length > suffix.length then
      [String.ofList (cs.take (cs.length - suffix.length + keep))]
    else []
  strip "'s" 0 ++ strip "'S" 0 ++ strip "s'" 1

/-- Replace curly apostrophes by straight ones and drop apostrophes at either end. -/
def normalizeWord (raw : String) : String :=
  let cs := raw.toList.map fun c => if c == '’' then '\'' else c
  String.ofList ((cs.dropWhile (· == '\'')).reverse.dropWhile (· == '\'')).reverse

/-- Should this word be left unmarked? -/
def knownWord (d : Dictionary) (raw : String) : Bool :=
  let w := normalizeWord raw
  w.length ≤ 1 || w.any (fun c => c.isDigit || c.toNat ≥ 128) || inDictionary d w ||
    (stems w).any (inDictionary d)

/-- The word occupying positions `a` up to `b` of the document. -/
def wordAt (doc : Document) (a b : Nat) : String :=
  String.ofList ((doc.extract a b).toList.map (·.char))

/-- Scan the document from position `i` for `fuel` more positions. `start` is
where the word now being read began, if one is being read. -/
def spellScan (d : Dictionary) (doc : Document) : Nat → Nat → Option Nat → Array (Nat × Nat) → Array (Nat × Nat)
  | 0, _, _, out => out
  | fuel + 1, i, start, out =>
    let inWord := i < doc.size && isWordChar (doc.getD (i) default).char
    match start, inWord with
    | none, true => spellScan d doc fuel (i + 1) (some i) out
    | some a, false =>
      spellScan d doc fuel (i + 1) none (if !knownWord d (wordAt doc a i) then out.push (a, i) else out)
    | _, _ => spellScan d doc fuel (i + 1) start out

/-- The ranges `[first, last)` of the words to underline. Empty when no word
list has been supplied, so a missing list never marks the whole document. -/
def misspellings (d : Dictionary) (doc : Document) : Array (Nat × Nat) :=
  if d.isEmpty then #[] else spellScan d doc (doc.size + 1) 0 none #[]

/-- Up to eight listed words one typing slip away from `word`: one letter
missing, extra, wrong, or two neighbouring letters swapped. -/
def suggestions (d : Dictionary) (word : String) : List String :=
  let w := (normalizeWord word).toLower.toList
  let letters := "abcdefghijklmnopqrstuvwxyz'".toList
  let candidates : List (List Char) := (List.range (w.length + 1)).flatMap fun i =>
    let a := w.take i
    let b := w.drop i
    let deletes := match b with | _ :: t => [a ++ t] | [] => []
    let swaps := match b with | x :: y :: t => [a ++ y :: x :: t] | _ => []
    let replaces := match b with | _ :: t => letters.map (fun c => a ++ c :: t) | [] => []
    let inserts := letters.map fun c => a ++ c :: b
    deletes ++ swaps ++ replaces ++ inserts
  let found := candidates.filterMap fun c =>
    let s := String.ofList c
    if s.toList == w then none
    else if d.contains s || extraWords.contains s then some s
    else if d.contains (capitalize s) then some (capitalize s)
    else none
  let capital := match (normalizeWord word).toList with | c :: _ => c.isUpper | [] => false
  (found.eraseDups.take 8).map fun s => if capital then capitalize s else s

end LeanWrite
