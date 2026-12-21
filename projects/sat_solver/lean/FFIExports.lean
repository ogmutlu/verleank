import FFI.Codec
import GeneratedTypes
import Impl
import GeneratedSpec
import Spec
import SpecEquiv
import Proof

namespace FFIExports

def dec_Lit (c : FFI.Codec.Cursor) : Option (GeneratedTypes.Lit × FFI.Codec.Cursor) := do
  let (f0, c) ← FFI.Codec.decInt c
  let (f1, c) ← FFI.Codec.decBool c
  pure (GeneratedTypes.Lit.mk f0 f1, c)

def dec_CNF (c : FFI.Codec.Cursor) : Option (GeneratedTypes.CNF × FFI.Codec.Cursor) := do
  let (f0, c) ← FFI.Codec.decInt c
  let (f1, c) ← (FFI.Codec.decArray (FFI.Codec.decArray dec_Lit)) c
  pure (GeneratedTypes.CNF.mk f0 f1, c)

def enc_SatResult (acc : ByteArray) (v : GeneratedTypes.SatResult) : ByteArray :=
  match v with
  | .Sat f0 =>
    let acc := acc.push 0
    (FFI.Codec.encArray FFI.Codec.encBool) acc f0
  | .Unsat => acc.push 1

def decode_solve_sat (req : ByteArray) : Option (GeneratedTypes.CNF) := do
  let _verleank_c : FFI.Codec.Cursor := ⟨req, 0⟩
  let (_verleank_arg_0, _verleank_c) ← dec_CNF _verleank_c
  FFI.Codec.ensureEOF _verleank_c
  pure _verleank_arg_0

@[export verleank_solve_sat]
def export_solve_sat (req : ByteArray) : ByteArray :=
  match decode_solve_sat req with
  | none => FFI.Codec.encProtocolError "verleank FFI binary decode error"
  | some _verleank_arg_0 =>
      FFI.Codec.encOk (enc_SatResult ByteArray.empty (Impl.solve_sat _verleank_arg_0))

theorem export_solve_sat_sound (req : ByteArray)
    (h_ok : FFI.Codec.respTag (export_solve_sat req) = some 0) :
    ∃ _verleank_arg_0,
      decode_solve_sat req = some _verleank_arg_0 ∧
      export_solve_sat req = FFI.Codec.encOk (enc_SatResult ByteArray.empty (Impl.solve_sat _verleank_arg_0)) ∧
      ((GeneratedSpec.solve_sat_pre _verleank_arg_0) → (Spec.solve_sat_post _verleank_arg_0 (Impl.solve_sat _verleank_arg_0))) := by
  unfold export_solve_sat at h_ok ⊢
  cases hdec : decode_solve_sat req with
  | none =>
    simp only [hdec, FFI.Codec.respTag_encProtocolError] at h_ok
    cases h_ok
  | some _verleank_arg_0 =>
    rw [hdec] at h_ok
    dsimp only at h_ok ⊢
    exact ⟨_verleank_arg_0, rfl, rfl, fun hpre => solve_sat_correct _verleank_arg_0 ((SpecEquiv.solve_sat_pre_equiv _verleank_arg_0).mpr hpre)⟩

def decode_solve_dimacs (req : ByteArray) : Option (Int × (Array Int)) := do
  let _verleank_c : FFI.Codec.Cursor := ⟨req, 0⟩
  let (_verleank_arg_0, _verleank_c) ← FFI.Codec.decInt _verleank_c
  let (_verleank_arg_1, _verleank_c) ← FFI.Codec.decArrayInt _verleank_c
  FFI.Codec.ensureEOF _verleank_c
  pure (_verleank_arg_0, _verleank_arg_1)

@[export verleank_solve_dimacs]
def export_solve_dimacs (req : ByteArray) : ByteArray :=
  match decode_solve_dimacs req with
  | none => FFI.Codec.encProtocolError "verleank FFI binary decode error"
  | some (_verleank_arg_0, _verleank_arg_1) =>
      FFI.Codec.encOk (FFI.Codec.encArrayInt ByteArray.empty (Impl.solve_dimacs _verleank_arg_0 _verleank_arg_1))

theorem export_solve_dimacs_sound (req : ByteArray)
    (h_ok : FFI.Codec.respTag (export_solve_dimacs req) = some 0) :
    ∃ _verleank_arg_0 _verleank_arg_1,
      decode_solve_dimacs req = some (_verleank_arg_0, _verleank_arg_1) ∧
      export_solve_dimacs req = FFI.Codec.encOk (FFI.Codec.encArrayInt ByteArray.empty (Impl.solve_dimacs _verleank_arg_0 _verleank_arg_1)) ∧
      ((GeneratedSpec.solve_dimacs_pre _verleank_arg_0 _verleank_arg_1) → (Spec.solve_dimacs_post _verleank_arg_0 _verleank_arg_1 (Impl.solve_dimacs _verleank_arg_0 _verleank_arg_1))) := by
  unfold export_solve_dimacs at h_ok ⊢
  cases hdec : decode_solve_dimacs req with
  | none =>
    simp only [hdec, FFI.Codec.respTag_encProtocolError] at h_ok
    cases h_ok
  | some _verleank_args =>
    rcases _verleank_args with ⟨_verleank_arg_0, _verleank_arg_1⟩
    rw [hdec] at h_ok
    dsimp only at h_ok ⊢
    exact ⟨_verleank_arg_0, _verleank_arg_1, rfl, rfl, fun hpre => solve_dimacs_correct _verleank_arg_0 _verleank_arg_1 ((SpecEquiv.solve_dimacs_pre_equiv _verleank_arg_0 _verleank_arg_1).mpr hpre)⟩

end FFIExports
