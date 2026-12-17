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
   a digit or a non-English letter (the checker is for English only), or is
   written wholly in capital letters (an acronym such as "DOCX" or "NASA").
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
  w.length ≤ 1 || w.any (fun c => c.isDigit || c.toNat ≥ 128) || w.all Char.isUpper || inDictionary d w ||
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

/-- Very common English words. A suggestion that is one of these is offered
before the others, so that "teh" gives "the" first. -/
def commonWords : List String :=
  ["the", "be", "to", "of", "and", "a", "in", "that", "have", "it", "for", "not", "on", "with", "he", "as",
   "you", "do", "at", "this", "but", "his", "by", "from", "they", "we", "say", "her", "she", "or", "an",
   "will", "my", "one", "all", "would", "there", "their", "what", "so", "up", "out", "if", "about", "who",
   "get", "which", "go", "me", "when", "make", "can", "like", "time", "no", "just", "him", "know", "take",
   "people", "into", "year", "your", "good", "some", "could", "them", "see", "other", "than", "then", "now",
   "look", "only", "come", "its", "over", "think", "also", "back", "after", "use", "two", "how", "our",
   "work", "first", "well", "way", "even", "new", "want", "because", "any", "these", "give", "day", "most",
   "us", "is", "are", "was", "were", "been", "has", "had", "said", "did", "more", "very", "where", "much",
   "should", "through", "before", "here", "many", "those", "while", "still", "each", "such", "does", "made"]

/-- Up to eight listed words one typing slip away from `word`: two
neighbouring letters swapped, one letter extra, one wrong, or one missing.
They are offered in this order: very common words first; then words listed
in lower case before those listed only with a capital (names); within that,
swapped letters, then an extra letter, then a wrong letter, then a missing
letter. A capitalised word gets capitalised suggestions. -/
def suggestions (d : Dictionary) (word : String) : List String :=
  let w := (normalizeWord word).toLower.toList
  let letters := "abcdefghijklmnopqrstuvwxyz'".toList
  let places := List.range (w.length + 1)
  let swaps : List (List Char) := places.flatMap fun i =>
    match w.drop i with | x :: y :: t => [w.take i ++ y :: x :: t] | _ => []
  let replaces : List (List Char) := places.flatMap fun i =>
    match w.drop i with | _ :: t => letters.map (fun c => w.take i ++ c :: t) | [] => []
  let inserts : List (List Char) := places.flatMap fun i => letters.map fun c => w.take i ++ c :: w.drop i
  let deletes : List (List Char) := places.flatMap fun i =>
    match w.drop i with | _ :: t => [w.take i ++ t] | [] => []
  let candidates := ((swaps ++ deletes ++ replaces ++ inserts).map String.ofList).filter (·.toList != w)
  let plain := candidates.filter fun s => d.contains s || extraWords.contains s
  let names := (candidates.filter fun s => !(d.contains s || extraWords.contains s) && d.contains (capitalize s)).map capitalize
  let found := plain.filter commonWords.contains ++ plain.filter (!commonWords.contains ·) ++ names
  let capital := match (normalizeWord word).toList with | c :: _ => c.isUpper | [] => false
  (found.eraseDups.take 8).map fun s => if capital then capitalize s else s

end LeanWrite
