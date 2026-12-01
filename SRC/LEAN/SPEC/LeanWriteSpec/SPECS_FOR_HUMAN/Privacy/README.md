# Privacy

Requested policy (not yet proved): no information is saved online or to any file
except the intended content of a user-requested save, or preferences explicitly
updated by the user while **Privacy mode** is off. Privacy mode is the requested
name for what the user recalls calling Local mode; this reorganization does not
implement or rename a control in the application.

The two checked propositions below prove only that selection and typing style
are omitted from the native representation. They do not constrain where or when
the application writes, or prove the broader requested policy.

Known implementation conflicts: `SRC/NATIVE/App.m` schedules recovery writes;
`SRC/NATIVE/Features.m` writes recovery copies; `SRC/NATIVE/Layout.m` writes
`.bak` files; `SRC/NATIVE/Office.m` uses temporary files during Pages conversion.
These behaviors need reconciliation with the requested write policy before it
can be claimed. OS-managed caches, swap and platform services are also outside
the present Lean proof boundary.

PRIMARY now means a root of the proof dependency graph, including unused
helper-looking statements. This is a structural classification, not a claim
that every root is a user-facing promise.

## Checked primary specifications (2)

### Serialization

Source: [Serialization.lean](Serialization.lean).

- `nativeFile_omits_selection`: Changing selection endpoints does not change the saved native representation: the format intentionally omits selection.
- `nativeFile_omits_typing`: Changing the style for future typing does not change the native file: this transient state is not serialized.

[All primary roots](../README.md) · [Secondary dependencies](../../SECONDARY_SPECS/README.md) · [Complete graph](../../../DEPENDENCIES.md).
