import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedQuotient
import IPRADerivations.Foundations.SignedGridProduct
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Scaling signed vectors by a rational number

A division-free identity on the integer vector determines the
canonical norm and any integral value of the scaled vector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSignedScale

open_ipra
open LeanProofs.IPRA.Foundations.SignedGram (square square_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct (scaleBody scaleData scale_body_at)
open RationalSignedQuotient (quotient)
open RationalSignedPairing (squares)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D x i j N a : PTm n} {f : ZB} {c : ZT n}

def scaled (f : ZB) := quotient (scaleBody f)
def data (c : ZT n) (D x : PTm n) := pairT D (scaleData c x)

theorem subst_data {m : ℕ} (σ : Fin n → PTm m) (c : ZT n) (D x : PTm n) :
    Syn.subst σ (data c D x) = data (c.subst σ) (Syn.subst σ D) (Syn.subst σ x) := by
  simp only [data,scaleData,subst_pairT,ZT.subst]

theorem scaled_value (f : ZB) (i x : PTm n) (c : ZT n) :
    Γ ⊢[PRAAx] ZT.eq ((scaleBody f).val i (scaleData c x)) (c * f.val i x) :=
  ZT.eq_of_parts (scale_body_at _ _ _ _).andE₁ (scale_body_at _ _ _ _).andE₂

theorem scaled_norm (f : ZB) (N x : PTm n) (c : ZT n) :
    ZT.toZ Γ ((square (scaleBody f)).sum N (scaleData c x)) =
      ZT.toZ Γ (ZT.sq c) * ZT.toZ Γ ((square f).sum N x) := by
  apply ZB.toZ_sum_scale
  ipra_enter [_hi] using [scaleData,ZT.subst_sq,ZB.subst_val]
  ipra_scope i sh Δ shifting [x]
  apply ZT.derive
  rw [square_at,square_at,ZT.toZ_sq]
  have a := ZT.toZ_eq (scaled_value (Γ := Δ) f i x' (c.subst (fun i => var i.succ)))
  refine (congrArg (· ^ 2) a).trans ?_
  simp only [ZT.toZ_mul,ZT.toZ_sq,_root_.mul_pow]
  rfl

theorem at_equal (c : ZT n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] ZT.eq (f.val i x) (f.val j x)) :
    Γ ⊢[PRAAx] inst2 (scaled f) i (data c D x) ≐ inst2 (scaled f) j (data c D x) := by
  apply RationalSignedQuotient.at_equal hd
  apply ZT.derive
  rw [ZT.toZ_eq (scaled_value _ _ _ _),ZT.toZ_eq (scaled_value _ _ _ _),ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq e]

theorem at_nat (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] ZT.eq (c * f.val i x) (ZT.ofNat D * ZT.ofNat a)) :
    Γ ⊢[PRAAx] inst2 (scaled f) i (data c D x) ≐ natCode a :=
  RationalSignedQuotient.at_nat hd (ZT.derive ((ZT.toZ_eq (scaled_value _ _ _ _)).trans (ZT.toZ_eq e)))

theorem squares_nat (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] ZT.eq (ZT.sq c * (square f).sum N x) (ZT.ofNat (D*D) * ZT.ofNat a)) :
    Γ ⊢[PRAAx] squares (scaled f) N (data c D x) ≐ natCode a := by
  apply RationalSignedQuotient.squares_nat hd
  apply ZT.derive
  rw [scaled_norm,← ZT.toZ_mul]
  exact ZT.toZ_eq e

#print axioms at_equal
#print axioms squares_nat

end LeanProofs.IPRA.Analysis.RationalSignedScale
