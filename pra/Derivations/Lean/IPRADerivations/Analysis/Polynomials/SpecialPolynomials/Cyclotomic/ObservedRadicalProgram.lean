import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.BlockPowerObservation
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ObservedRadicalProduct
import IPRADerivations.Core.ShiftInstantiation

/-! # Reading approximate radical powers by blocks

The quotient gives the radical exponent. The remainder gives the power
of the cyclotomic generator inside that block. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues (label subst_label)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {m : ℕ}

def program (N P A p Q : PTm 1) : PTm 3 :=
  let up (t : PTm 1) := inst1 t (var 2 : PTm 3)
  let h := phi (up P)
  sample (up N) (up P) (up A) (up p) (var 1) (up Q) (quo (var 0) h) (rem (var 0) h)

theorem program_inst (N P A p Q : PTm 1) (i j x : PTm m) :
    inst3 (program N P A p Q) i j x =
      sample (inst1 N x) (inst1 P x) (inst1 A x) (inst1 p x) j (inst1 Q x)
        (quo i (phi (inst1 P x))) (rem i (phi (inst1 P x))) := by
  simp only [inst3,program,subst_sample,quo,rem,phi,subst_ap2,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem program_at (N P A p Q i j : PTm 1) :
    inst3 (program N P A p Q) i j (var 0) =
      sample N P A p j Q (quo i (phi P)) (rem i (phi P)) := by
  simp only [program_inst,inst1_var]

private theorem sample_block {Γ : List (Fm PTm m)} (N P A p Q j s : PTm m) {b : PTm m}
    (hb : Γ ⊢[PRAAx] lt b (phi P)) :
    Γ ⊢[PRAAx] sample N P A p j Q (quo (s*phi P+b) (phi P)) (rem (s*phi P+b) (phi P)) ≐
      sample N P A p j Q s b := by
  have hh := Common.pos_of_one_le (le_trans (Common.one_le_succ b) hb)
  have qr := div_mod_unique_at hh (congrAdd (mul_comm s (phi P)) (.eqRefl b)) hb
  ipra_rw [qr.andE₁,qr.andE₂] using [subst_sample]

variable {Γ : List (Fm PTm 1)}

theorem program_block (N P A p Q j s : PTm 1) {b : PTm 1}
    (hb : Γ ⊢[PRAAx] lt b (phi P)) :
    Γ ⊢[PRAAx] inst3 (program N P A p Q) (s*phi P+b) j (var 0) ≐ sample N P A p j Q s b := by
  rw [program_at]
  exact sample_block N P A p Q j s hb

theorem program_scaled (N P A p Q j s : PTm 1) :
    Γ ⊢[PRAAx] scaled (program N P A p Q) j (var 0) s (phi P)
      (power (root N P A p j Q) s) p P (label P j) := by
  unfold scaled
  ipra_enter [hb] using [phi,subst_power,subst_root,subst_label]
  rw [program_inst N P A p Q _ _ (var 1 : PTm 2)]
  simp only [Instantiation.substitute_slot]
  let up (t : PTm 1) := Syn.shift t
  refine (sample_block (up N) (up P) (up A) (up p) (up Q) (up j) (up s) hb).eqTrans ?_
  exact qmul_congr (.eqRefl _) ((observation_basis (up p) (up P) (up j) hb).eqSymm.eqTrans
    (observation_standard (up p) (up P) (label (up P) (up j)) hb))

#print axioms program
#print axioms program_inst
#print axioms program_at
#print axioms program_block
#print axioms program_scaled

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
