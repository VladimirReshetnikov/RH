import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarResidue

/-! # Residues and exact differences of signed rational entries

For a signed numerator a − b the nonnegative representative a + (q − 1)b
has the same residue. Subtracting b from its quotient restores the signed
quotient, including for negative entries. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (represents multiply add_guard)
open RationalDivision (subtract)
open RationalIntegerNormalization (integerCode integerCode_congr subst_integerCode)
open RationalPrimeDivisibility (pairRepresentative subst_pairRepresentative)
open RationalSignedInteger (code_of_value normalize_one code_mul)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q x y : PTm n}

def digit (q t : PTm n) := rem (pairRepresentative q (fstT t)) q

private def whole (q t : PTm n) : ZT n :=
  ⟨quo (pairRepresentative q (fstT t)) q, sndT (fstT t)⟩

def step (q x y : PTm n) := integerCode (whole q x - whole q y)

ipra_subst digit [subst_pairRepresentative]
private theorem subst_whole {m : ℕ} (σ : Fin n → PTm m) (q t : PTm n) :
    ZT.subst σ (whole q t) = whole (Syn.subst σ q) (Syn.subst σ t) := by
  simp only [whole,ZT.subst,subst_pairRepresentative,subst_fstT,subst_sndT,quo,subst_ap2]

ipra_subst step [subst_integerCode,ZT.subst_sub,subst_whole]

theorem digit_lt (t : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (digit q t) q :=
  (div_mod_at (Common.pos_of_one_le hq)).andE₂

private theorem read_whole (t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] ZT.eq (numeratorOf t) (ZT.ofNat q * whole q t + ZT.ofNat (digit q t)) := by
  have h := (div_mod_at (x := pairRepresentative q (fstT t)) (Common.pos_of_one_le hq)).andE₁
  apply ZT.derive
  rw [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat]
  simp only [ZT.toZ,numeratorOf,whole,digit,pairRepresentative] at h ⊢
  ipra_lc natEq h + Groth.ι (Q.mk Γ (sndT (fstT t))) * natEq (eq_add_of_le hq)

theorem step_integral (q x y : PTm n) : Γ ⊢[PRAAx] denominatorOf (step q x y) ≐ one :=
  congrSucc (snd_pair _ zero)

private theorem integral_value (h : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] represents x (numeratorOf x) one := by
  unfold represents
  ipra_lc ZT.toZ Γ (numeratorOf x) * natEq h

theorem digit_difference (hq : Γ ⊢[PRAAx] le one q)
    (ix : Γ ⊢[PRAAx] denominatorOf x ≐ one) (iy : Γ ⊢[PRAAx] denominatorOf y ≐ one)
    (eq : Γ ⊢[PRAAx] digit q x ≐ digit q y) :
    Γ ⊢[PRAAx] subtract x y ≐ multiply (natCode q) (step q x y) := by
  have sub := code_of_value (add_guard _ _) (GaussianRationalHorner.scalar_add_same _ _ _ _ _
    (le_refl one) (integral_value ix) (RationalRepresentations.represents_negative _ _ _ (integral_value iy)))
  have mul := (RationalAlgebra.multiply_congr (normalize_one (ZT.ofNat q) (Γ := Γ))
    (.eqRefl (step q x y))).eqTrans (code_mul _ (whole q x - whole q y))
  refine sub.eqTrans ((integerCode_congr ?_).eqTrans mul.eqSymm)
  ipra_lc ZT.toZ_eq (read_whole x hq) - ZT.toZ_eq (read_whole y hq) + natEq eq

#print axioms digit_lt
#print axioms digit_difference

end LeanProofs.IPRA.Analysis.RationalLatticeBox
