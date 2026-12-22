import FFI.Codec
import GeneratedTypes
import Impl
import GeneratedSpec
import Proof

namespace FFIExports

def dec_Value_go : Nat → FFI.Codec.Cursor → Option (GeneratedTypes.Value × FFI.Codec.Cursor)
  | 0, _ => none
  | fuel + 1, c => do
    let (tag, c) ← FFI.Codec.decByte c
    if tag == 0 then
      pure (GeneratedTypes.Value.Null, c)
    else if tag == 1 then
      let (f0, c) ← FFI.Codec.decBool c
      pure (GeneratedTypes.Value.Flag f0, c)
    else if tag == 2 then
      let (f0, c) ← FFI.Codec.decInt c
      pure (GeneratedTypes.Value.Number f0, c)
    else if tag == 3 then
      let (f0, c) ← FFI.Codec.decArrayInt c
      pure (GeneratedTypes.Value.Text f0, c)
    else if tag == 4 then
      let (f0, c) ← (FFI.Codec.decArray (dec_Value_go fuel)) c
      pure (GeneratedTypes.Value.Items f0, c)
    else if tag == 5 then
      let (f0, c) ← (FFI.Codec.decArray FFI.Codec.decArrayInt) c
      let (f1, c) ← (FFI.Codec.decArray (dec_Value_go fuel)) c
      pure (GeneratedTypes.Value.Entries f0 f1, c)
    else
      none

def dec_Value (c : FFI.Codec.Cursor) : Option (GeneratedTypes.Value × FFI.Codec.Cursor) :=
  dec_Value_go (min (c.buf.size - c.pos + 1) 1000) c

def decode_dump (req : ByteArray) : Option (GeneratedTypes.Value) := do
  let _verleank_c : FFI.Codec.Cursor := ⟨req, 0⟩
  let (_verleank_arg_0, _verleank_c) ← dec_Value _verleank_c
  FFI.Codec.ensureEOF _verleank_c
  pure _verleank_arg_0

@[export verleank_dump]
def export_dump (req : ByteArray) : ByteArray :=
  match decode_dump req with
  | none => FFI.Codec.encProtocolError "verleank FFI binary decode error"
  | some _verleank_arg_0 =>
      FFI.Codec.encOk (FFI.Codec.encArrayInt ByteArray.empty (Impl.dump _verleank_arg_0))

theorem export_dump_sound (req : ByteArray)
    (h_ok : FFI.Codec.respTag (export_dump req) = some 0) :
    ∃ _verleank_arg_0,
      decode_dump req = some _verleank_arg_0 ∧
      export_dump req = FFI.Codec.encOk (FFI.Codec.encArrayInt ByteArray.empty (Impl.dump _verleank_arg_0)) ∧
      ((GeneratedSpec.dump_pre _verleank_arg_0) → (GeneratedSpec.dump_post _verleank_arg_0 (Impl.dump _verleank_arg_0))) := by
  unfold export_dump at h_ok ⊢
  cases hdec : decode_dump req with
  | none =>
    simp only [hdec, FFI.Codec.respTag_encProtocolError] at h_ok
    cases h_ok
  | some _verleank_arg_0 =>
    rw [hdec] at h_ok
    dsimp only at h_ok ⊢
    exact ⟨_verleank_arg_0, rfl, rfl, fun hpre => dump_correct _verleank_arg_0 hpre⟩

end FFIExports
