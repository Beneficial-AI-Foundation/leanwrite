import LeanWrite

/-!
Secondary specifications: FileContents.
Classification follows the elaborated proof dependency graph.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
Decoding the LeanWrite file written for a document, before any checks are applied, gives back every stored part of that document: characters with formatting, page settings, attached items, named styles, tracked changes, the Track Changes switch and the next identifier.
-/
def file_decodes_to_stored_document : Prop :=
  ∀ (s : Snapshot), parseNative (nativeFile s) =
    .ok { doc := s.doc, page := s.page, annotations := s.annotations, styles := s.styles,
          tracking := s.tracking, revisions := s.revisions, nextId := s.nextId }

end LeanWrite.Spec
