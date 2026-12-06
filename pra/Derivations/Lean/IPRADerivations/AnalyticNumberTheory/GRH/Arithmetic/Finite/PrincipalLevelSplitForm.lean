import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelPositiveForm
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelSplitRoot

/-! The computed split root supplies the original positive initial
form for each prime selected at the principal conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelSplitForm

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open PrincipalLevelQuadraticForm (Form discriminant value)
open PrincipalLevelPositiveForm (initial initial_form trailingNat)
open PrincipalLevelSplitRoot (formConstant form_constant_eq splitCoordinate split_coordinate_spec rem_one_of_conductor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem field_constant_positive (d : PTm n) (h : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] le one (formConstant d) := by
  let D := formConstant d
  have exactDiv := form_constant_eq d h
  refine .orE (zero_or_succ D) ?_ (Common.one_le_of_pos Prf.hyp0)
  have cleared : (D ≐ zero) :: Γ ⊢[PRAAx] succ d ≐ zero :=
    (succ_eq_add_one d).eqTrans (exactDiv.wk.eqTrans
      ((congrMul (.eqRefl (two*two)) Prf.hyp0).eqTrans (mul_zero _)))
  exact .botE _ (succ_ne_zero cleared)

/-- The canonical form attached to a split prime and the original
field discriminant. -/
def computedForm (d p : PTm n) : Form n :=
  initial (formConstant d) p (splitCoordinate d p)

theorem computed_form_spec (d p : PTm n)
    (hd : Γ ⊢[PRAAx] prime d) (hp : Γ ⊢[PRAAx] prime p)
    (dCong : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (pCong : Γ ⊢[PRAAx] rem p ((two*two)*d) ≐ one) :
    let D := formConstant d
    let f := computedForm d p
    Γ ⊢[PRAAx] (d+one ≐ (two*two)*D) ⋏ discriminant (ZT.ofNat D) f ⋏
      ZT.eq (value f (ZT.natLit 1) (ZT.natLit 0)) (ZT.ofNat p) ⋏
      le one (trailingNat f) ⋏ ZT.eq f.trailing (ZT.ofNat (trailingNat f)) := by
  intro D f
  have spec := split_coordinate_spec d p hd hp dCong pCong
  exact .andI spec.andE₁ (initial_form D p (splitCoordinate d p)
    (field_constant_positive d dCong) (le_trans Common.one_le_two hp.andE₁) spec.andE₂.andE₂)

/-- Read a prime in the actual principal progression into its
computed initial form. -/
theorem principal_initial_form (d p Q : PTm n)
    (hd : Γ ⊢[PRAAx] prime d) (hp : Γ ⊢[PRAAx] prime p)
    (dCong : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (divides : Γ ⊢[PRAAx] dvd ((two*two)*d) Q)
    (pCong : Γ ⊢[PRAAx] rem p Q ≐ one) :
    let D := formConstant d
    let f := computedForm d p
    Γ ⊢[PRAAx] (d+one ≐ (two*two)*D) ⋏ discriminant (ZT.ofNat D) f ⋏
      ZT.eq (value f (ZT.natLit 1) (ZT.natLit 0)) (ZT.ofNat p) ⋏
      le one (trailingNat f) ⋏ ZT.eq f.trailing (ZT.ofNat (trailingNat f)) := by
  have guard : Γ ⊢[PRAAx] le two ((two*two)*d) :=
    le_trans LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares.one_lt_four
      (le_congr (Common.mul_one_right (two*two)) (.eqRefl _)
        (mul_le_mul_left (two*two) (le_trans Common.one_le_two hd.andE₁)))
  exact computed_form_spec d p hd hp dCong
    (rem_one_of_conductor p Q ((two*two)*d) hQ guard divides pCong)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelSplitForm
