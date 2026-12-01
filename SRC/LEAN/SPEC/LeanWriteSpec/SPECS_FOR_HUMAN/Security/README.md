# Security

Requested policy (not yet proved): nobody outside the local computer can connect
to the app, and the app sends or receives no information outside that computer,
except when the user explicitly opens or saves a file on a remote volume.
The final example, “the app won't read”, is incomplete; its object is awaiting
clarification and has not been guessed.

There are currently **no checked Security propositions**. The existing dispatch
proofs concern editor state, not transport isolation. Establishing these policies
requires a model and implementation audit of native I/O, subprocesses, platform
services and file access, with the remote-volume exception tied to user intent.
No network isolation guarantee follows from this reorganization.

PRIMARY now means a root of the proof dependency graph, including unused
helper-looking statements. This is a structural classification, not a claim
that every root is a user-facing promise.

## Checked primary specifications (0)

None yet. The requested policy above remains an open obligation.

[All primary roots](../README.md) · [Secondary dependencies](../../SECONDARY_SPECS/README.md) · [Complete graph](../../../DEPENDENCIES.md).
