import IPRADerivations.Algebra.FiniteAlgebra.CyclicRepresentatives
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonConstantClearing
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProfileRows
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PrimitiveMomentComparison
import IPRADerivations.Combinatorics.NewtonShiftNumerals

/-! # Initial values of the Newton moments

The denominator N E for a constant coefficient corresponds to E
for its trace. Read the three odd rows over this same denominator.
Linear combinations give the binomial sums of the first three
numerators directly, without division by a signed quantity. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (mk_shift_one mk_shift_three mk_shift_five)
open CyclicRepresentatives (coeff entry_of_eq entry_add entry_nat_scale entry_neg)
open Ramanujan.PrimitiveMoments (Initial denom s₁ s₂ s₃)
open RationalArithmetic (represents)
open RationalRepresentations (scalar_congr)
open RationalSignedInteger (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N E u v w : PTm n}

private theorem clear_twice {a : ZT n} {D m : PTm n} {K : ZT n}
    (hn : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] RationalArithmetic.multiply (scale N m) (entry (projected N m) zero) ≐
      RationalIntegerNormalization.integerCode K)
    (ha : Γ ⊢[PRAAx] coeff (rationalScale N (natCode two) (projected N m)) zero a D) :
    Γ ⊢[PRAAx] ZT.eq ((-ZT.ofNat (denominator N m)) * a)
      (ZT.ofNat D * (ZT.ofNat two * K)) :=
  clear_constant hc (natCode_represents two)
    (scalar_congr (rational_scale_at N (natCode two) (projected N m) zero hn)
      (ZT.derive rfl) (.eqRefl D) ha)

theorem mass_initial (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one E)
    (hu : Γ ⊢[PRAAx] represents (mass N zero) (ZT.ofNat u) (N*E))
    (hv : Γ ⊢[PRAAx] represents (mass N one) (ZT.ofNat v) (N*E))
    (hw : Γ ⊢[PRAAx] represents (mass N two) (ZT.ofNat w) (N*E)) :
    Initial Γ N E u v w := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have h1 := le_trans Common.one_le_two hn
  have h0 : Γ ⊢[PRAAx] lt zero N := h1
  have hd := Common.one_le_mul N E h1 he
  have r₁ := clear_constant_unscaled (projected_constant_one h1)
    (entry_of_eq (row_profile_one hn).eqSymm (entry_neg h0 hu))
  have r₃ := clear_twice h1 (projected_constant_three h1)
    (entry_of_eq (row_profile_three hn).eqSymm (entry_add h0 hd hu (entry_nat_scale (num 3) h0 hv)))
  have r₅ := clear_twice h1 (projected_constant_five h1)
    (entry_of_eq (row_profile_five hn).eqSymm (entry_neg h0 (entry_add h0 hd
      (entry_nat_scale two h0 hu) (entry_nat_scale (num 15) h0 (entry_add h0 hd hv hw)))))
  refine ⟨large,he,?_,?_,?_⟩
  · apply Common.mul_cancel_eq (Common.pos_of_one_le h1)
    ipra_lc [denom,s₁,denominator,mk_shift_one] 5040 * ZT.toZ_eq r₁
  · apply Common.mul_cancel_eq (Common.pos_of_one_le h1)
    ipra_lc [denom,s₂,denominator,mk_shift_one,mk_shift_three]
      3360 * ZT.toZ_eq r₁ - 42 * ZT.toZ_eq r₃
  · have hp : Γ ⊢[PRAAx] le one (num 15 * N) := Common.one_le_mul _ _ (by ipra_le 14) h1
    apply Common.mul_cancel_eq (Common.pos_of_one_le hp)
    ipra_lc [denom,s₃,denominator,mk_shift_one,mk_shift_three,mk_shift_five]
      40320 * ZT.toZ_eq r₁ - 630 * ZT.toZ_eq r₃ + 2 * ZT.toZ_eq r₅

#print axioms mass_initial

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
