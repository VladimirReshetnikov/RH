import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator

/-! In the original Fourier shift, a coefficient of `ξ+(γ+b)`
has denominator M·P² if the input denominators are M, P, and P². -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierShiftDenominator

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add represents)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalSignedCommonDenominator (rescale add_same represented_normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (M P : PTm n) := M*(P*P)

def numerator (M P : PTm n) (x y z : ZT n) : ZT n :=
  ZT.ofNat (P*P)*x + (ZT.ofNat (M*P)*y + ZT.ofNat M*z)

ipra_subst denominator
ipra_subst numerator [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]

theorem denominator_positive (M P : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (denominator M P) :=
  Common.one_le_mul M (P*P) hM (Common.one_le_mul P P hP hP)

/-- The common denominator is specific to the three actual input
scales, with no product over the coefficient rows. -/
theorem shift_represents (M P a b c : PTm n) (x y z : ZT n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] represents a x M) (hb : Γ ⊢[PRAAx] represents b y P)
    (hc : Γ ⊢[PRAAx] represents c z (P*P)) :
    Γ ⊢[PRAAx] represents (add a (add b c)) (numerator M P x y z) (denominator M P) := by
  let D := denominator M P
  have hD := denominator_positive M P hM hP
  have xi : Γ ⊢[PRAAx] represents a (ZT.ofNat (P*P)*x) D := by
    ipra_lc [represents,D,denominator] ZT.toZ_eq (rescale a M (P*P) x ha)
  have gamma : Γ ⊢[PRAAx] represents b (ZT.ofNat (M*P)*y) D := by
    ipra_lc [represents,D,denominator] ZT.toZ_eq (rescale b P (M*P) y hb)
  have shift := rescale c (P*P) M z hc
  exact add_same a (add b c) D _ _ hD xi (add_same b c D _ _ hD gamma shift)

/-- The literal rational addition in the Fourier shift is the
canonical reduction of the computed signed numerator over M·P². -/
theorem shifted_coefficient (M P : PTm n) (x y z : ZT n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] add (normalize x M) (add (normalize y P) (normalize z (P*P))) ≐
      normalize (numerator M P x y z) (denominator M P) :=
  represented_normalize _ _ _ (denominator_positive M P hM hP) (RationalArithmetic.add_guard _ _)
    (shift_represents M P _ _ _ x y z hM hP
      (normalize_preserves_value x M hM) (normalize_preserves_value y P hP)
      (normalize_preserves_value z (P*P) (Common.one_le_mul _ _ hP hP)))

#print axioms shift_represents
#print axioms shifted_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierShiftDenominator
