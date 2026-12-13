import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierPeriodRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseMod

/-! The reference conditions on the order-two point and its two
quadratic multiples determine its characteristic in the principal
CM lattice. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumThetaCharacteristic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (borrow residue remainder subst_residue euclidean quotient)
open TerminalVacuumFourierPeriodRows (basisConstant)
open TerminalVacuumSignedPhaseMod (same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bit (a : ZT n) := remainder a two

def halfIntegral (a b : ZT n) : Fm PTm n := (bit a ≐ zero) ⋏ (bit b ≐ zero)

def betaFirst (d : PTm n) (b : ZT n) := -(ZT.ofNat (basisConstant d)*b)
def betaSecond (a b : ZT n) := a+b
def barFirst (d : PTm n) (a b : ZT n) := a+ZT.ofNat (basisConstant d)*b
def barSecond (a : ZT n) := -a

/-- Every signed coordinate has one of the two possible parity residues. -/
theorem bit_range (a : ZT n) :
    Γ ⊢[PRAAx] (bit a ≐ zero) ⋎ (bit a ≐ one) := by
  have h := (euclidean a two (Γ := Γ) Common.one_le_two).andE₂
  refine .orE (lt_or_le (bit a) one) ?_ ?_
  · exact .orI₁ (le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le _))
  · exact .orI₂ (le_antisymm (Order.le_of_lt_succ h.wk) Prf.hyp0)

/-- Natural bits read back unchanged through signed Euclidean reduction. -/
theorem bit_natural (r : PTm n) (hr : Γ ⊢[PRAAx] lt r two) :
    Γ ⊢[PRAAx] bit (ZT.ofNat r) ≐ r := by
  have e := (div_mod_unique_at (.eqRefl two) (by ipra_ring : Γ ⊢[PRAAx] r ≐ two*zero+r) hr).andE₂
  have read : Γ ⊢[PRAAx] bit (ZT.ofNat r) ≐ residue r zero two := by
    change Γ ⊢[PRAAx] residue (rem r two) (rem zero two) two ≐ residue r zero two
    ipra_congr (residue (var 0) (var 1) two : PTm 2) with [e,rem_zero two] using [subst_residue]
  have br : Γ ⊢[PRAAx] borrow r zero ≐ zero :=
    (Common.congrSg (zero_monus r)).eqTrans Signum.sg_zero
  unfold residue at read
  exact read.eqTrans ((monus_zero _).eqTrans
    ((congrAdd (.eqRefl _) ((congrMul br (.eqRefl two)).eqTrans (zero_mul _))).eqTrans (add_zero _)))

private theorem beta_first_even (d : PTm n) (b : ZT n) :
    Γ ⊢[PRAAx] bit (betaFirst d b) ≐ zero :=
  (same_residue two (betaFirst d b) (ZT.ofNat zero) (-(ZT.ofNat (succ (quo d (num 8)))*b))
    Common.one_le_two (by ipra_lc [betaFirst,basisConstant])).eqTrans (bit_natural zero (zero_lt_succ one))

private theorem bar_first_bit (d : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] bit (barFirst d a b) ≐ bit a :=
  same_residue two (barFirst d a b) a (ZT.ofNat (succ (quo d (num 8)))*b) Common.one_le_two
    (by ipra_lc [barFirst,basisConstant])

private theorem bar_second_bit (a : ZT n) : Γ ⊢[PRAAx] bit (barSecond a) ≐ bit a :=
  same_residue two (barSecond a) a (-a) Common.one_le_two (by ipra_lc [barSecond])

private theorem both_odd (a b : ZT n) (ha : Γ ⊢[PRAAx] bit a ≐ one) (hb : Γ ⊢[PRAAx] bit b ≐ one) :
    Γ ⊢[PRAAx] bit (betaSecond a b) ≐ zero := by
  have ea := ZT.toZ_eq (euclidean a two (Γ := Γ) Common.one_le_two).andE₁
  have eb := ZT.toZ_eq (euclidean b two (Γ := Γ) Common.one_le_two).andE₁
  exact (same_residue (Γ := Γ) two (betaSecond a b) (ZT.ofNat zero)
    (quotient a two+quotient b two+ZT.ofNat one) Common.one_le_two (by
      apply ZT.derive
      have ra := natEq ha
      have rb := natEq hb
      simp only [bit] at ra rb
      simp only [betaSecond,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat] at ea eb ⊢
      ipra_simps
      linear_combination ea + eb + ra + rb)).eqTrans (bit_natural zero (zero_lt_succ one))

/-- Multiplication by `β` and `1−β` detects the two nonzero local
components of the reference half-period. Their nonintegrality forces
the characteristic `(1/2,0)`. -/
theorem half_period (d : PTm n) (a b : ZT n)
    (noBeta : Γ ⊢[PRAAx] neg (halfIntegral (betaFirst d b) (betaSecond a b)))
    (noBar : Γ ⊢[PRAAx] neg (halfIntegral (barFirst d a b) (barSecond a))) :
    Γ ⊢[PRAAx] (bit a ≐ one) ⋏ (bit b ≐ zero) := by
  have ha : Γ ⊢[PRAAx] bit a ≐ one := by
    refine .orE (bit_range a) ?_ Prf.hyp0
    exact .botE _ (.impE noBar.wk (.andI ((bar_first_bit d a b).eqTrans Prf.hyp0)
      ((bar_second_bit a).eqTrans Prf.hyp0)))
  refine .andI ha (.orE (bit_range b) Prf.hyp0 ?_)
  exact .botE _ (.impE noBeta.wk (.andI (beta_first_even d b) (both_odd a b ha.wk Prf.hyp0)))

#print axioms half_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumThetaCharacteristic
