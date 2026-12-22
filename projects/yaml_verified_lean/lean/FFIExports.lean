import FFI.Codec
import GeneratedTypes
import Impl
import GeneratedSpec
import Proof

namespace FFIExports

def decode_write_quoted (req : ByteArray) : Option ((Array Int) × Int × Int × Int × Bool) := do
  let _verleank_c : FFI.Codec.Cursor := ⟨req, 0⟩
  let (_verleank_arg_0, _verleank_c) ← FFI.Codec.decArrayInt _verleank_c
  let (_verleank_arg_1, _verleank_c) ← FFI.Codec.decInt _verleank_c
  let (_verleank_arg_2, _verleank_c) ← FFI.Codec.decInt _verleank_c
  let (_verleank_arg_3, _verleank_c) ← FFI.Codec.decInt _verleank_c
  let (_verleank_arg_4, _verleank_c) ← FFI.Codec.decBool _verleank_c
  FFI.Codec.ensureEOF _verleank_c
  pure (_verleank_arg_0, _verleank_arg_1, _verleank_arg_2, _verleank_arg_3, _verleank_arg_4)

@[export verleank_write_quoted]
def export_write_quoted (req : ByteArray) : ByteArray :=
  match decode_write_quoted req with
  | none => FFI.Codec.encProtocolError "verleank FFI binary decode error"
  | some (_verleank_arg_0, _verleank_arg_1, _verleank_arg_2, _verleank_arg_3, _verleank_arg_4) =>
      FFI.Codec.encOk (FFI.Codec.encArrayInt ByteArray.empty (Impl.write_quoted _verleank_arg_0 _verleank_arg_1 _verleank_arg_2 _verleank_arg_3 _verleank_arg_4))

theorem export_write_quoted_sound (req : ByteArray)
    (h_ok : FFI.Codec.respTag (export_write_quoted req) = some 0) :
    ∃ _verleank_arg_0 _verleank_arg_1 _verleank_arg_2 _verleank_arg_3 _verleank_arg_4,
      decode_write_quoted req = some (_verleank_arg_0, _verleank_arg_1, _verleank_arg_2, _verleank_arg_3, _verleank_arg_4) ∧
      export_write_quoted req = FFI.Codec.encOk (FFI.Codec.encArrayInt ByteArray.empty (Impl.write_quoted _verleank_arg_0 _verleank_arg_1 _verleank_arg_2 _verleank_arg_3 _verleank_arg_4)) ∧
      ((GeneratedSpec.write_quoted_pre _verleank_arg_0 _verleank_arg_1 _verleank_arg_2 _verleank_arg_3 _verleank_arg_4) → (GeneratedSpec.write_quoted_post _verleank_arg_0 _verleank_arg_1 _verleank_arg_2 _verleank_arg_3 _verleank_arg_4 (Impl.write_quoted _verleank_arg_0 _verleank_arg_1 _verleank_arg_2 _verleank_arg_3 _verleank_arg_4))) := by
  unfold export_write_quoted at h_ok ⊢
  cases hdec : decode_write_quoted req with
  | none =>
    simp only [hdec, FFI.Codec.respTag_encProtocolError] at h_ok
    cases h_ok
  | some _verleank_args =>
    rcases _verleank_args with ⟨_verleank_arg_0, _verleank_arg_1, _verleank_arg_2, _verleank_arg_3, _verleank_arg_4⟩
    rw [hdec] at h_ok
    dsimp only at h_ok ⊢
    exact ⟨_verleank_arg_0, _verleank_arg_1, _verleank_arg_2, _verleank_arg_3, _verleank_arg_4, rfl, rfl, fun hpre => write_quoted_correct _verleank_arg_0 _verleank_arg_1 _verleank_arg_2 _verleank_arg_3 _verleank_arg_4 hpre⟩

end FFIExports
