import IPRADerivations.Algebra.DividedPowers.OrdinaryRing
import IPRADerivations.Algebra.FiniteSeries.ScalarProductSum
import IPRADerivations.Algebra.FiniteSeries.ProductSumPrefix
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # A jet with no constant term is the indeterminate times its lowered jet

`lowerJet N Z` has entries `Z₁, Z₂, …`. If the constant entry of `Z` vanishes,
then `Z = lowerJet N Z · T` in the jet ring, with no loss of precision: the top
entry of the product is `Z_{N−1}`. This is how the coordinates of the formal
point and its multiples become multiples of `T`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries entry_congr)
open Coefficients TableRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def lowerBody : PTm 2 := entry (var 1) (succ (var 0))

/-- The jet `Z₁, Z₂, …` of length `N`. -/
def lowerJet (N Z : PTm n) : PTm n := sequence lowerBody N Z
omit [Coefficients] in
ipra_subst lowerJet [subst_sequence]

omit [Coefficients] in
theorem lower_jet_at (N Z i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (lowerJet N Z) i ≐ entry Z (succ i) := by
  refine (sequence_decode lowerBody hi).eqTrans ?_
  ipra_eval [lowerBody,subst_entry]

omit [Coefficients] in
theorem monus_one_pred (i : PTm n) : Γ ⊢[PRAAx] monus i one ≐ pred i :=
  (monus_succ i zero).eqTrans (congrPred (monus_zero i))

omit [Coefficients] in
theorem succ_monus_one {i : PTm n} (s : Γ ⊢[PRAAx] i ≐ succ (pred i)) :
    Γ ⊢[PRAAx] succ (monus i one) ≐ i :=
  (congrSucc (monus_one_pred i)).eqTrans s.eqSymm

omit [Coefficients] in
theorem monus_one_lt {i N : PTm n} (s : Γ ⊢[PRAAx] i ≐ succ (pred i)) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (monus i one) N :=
  lt_congr (monus_one_pred i).eqSymm (.eqRefl _) (le_trans (Common.pred_lt s) (le_trans (le_succ_self i) hi))

omit [Coefficients] in
theorem one_le_of_succ {i : PTm n} (s : Γ ⊢[PRAAx] i ≐ succ (pred i)) : Γ ⊢[PRAAx] le one i :=
  le_congr (.eqRefl _) s.eqSymm (Common.one_le_succ _)

/-- The reduced form of `Z` is that of `lowerJet N Z · T`. -/
theorem lower_factor_table (q F R S N Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (h0 : Γ ⊢[PRAAx] entry Z zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) Z ≐
      jetAct q F R S N (coeffUnit q F R S) (jetMul q F R S N (lowerJet N Z) (indeterminateJet q F R S N)) := by
  have q1 := le_trans Common.one_le_two hq
  refine packed_vectors_eq_of_entries N _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hq,hF,hR,q1,h0] using [subst_jetAct,subst_jetMul,subst_lowerJet,
    subst_indeterminateJet,subst_entry]
  ipra_scope i sh Δ shifting [q,F,R,S,N,Z]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  ipra_cases (zero_or_succ i) as [z,s] with [hq,hF,hR,q1,h0,hi]
  · have before := jet_mul_monomial_before q' F' R' S' N' (lowerJet N' Z') one (coeffUnit q' F' R' S') i
      q1 hF hi (lt_congr z.eqSymm (.eqRefl _) (Common.lt_succ_of_le (zero_le zero)))
    refine mul_pair_congr _ _ _ _ (.eqRefl _) ((entry_congr (.eqRefl _) z).eqTrans (h0.eqTrans before.eqSymm))
  · have at1 := jet_mul_monomial_at q' F' R' S' N' (lowerJet N' Z') one (coeffUnit q' F' R' S') i
      q1 hF hi (one_le_of_succ s)
    have back := succ_monus_one s
    have low := monus_one_lt s hi
    have read := (lower_jet_at N' Z' _ low).eqTrans (entry_congr (.eqRefl _) back)
    refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (.eqRefl _) (at1.eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) read))).eqSymm
    exact (unit_square q' F' R' S' hq hF hR).eqSymm |> fun e =>
      (mul_pair_congr _ _ _ _ e (.eqRefl _)).eqTrans (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR)

variable [ModularCoefficients] (c : TableContext Γ)

/-- In the jet ring, a jet with no constant term is its lowered jet times `T`. -/
theorem indeterminate_factor (Z : PTm n) (h0 : Γ ⊢[PRAAx] entry Z zero ≐ coeffZero c.q c.F) :
    ofJet c Z = ofJet c (lowerJet c.N Z) * ofJet c (indeterminateJet c.q c.F c.R c.S c.N) := by
  rw [← of_jet_mul]
  exact (of_jet_eq c).2 (lower_factor_table c.q c.F c.R c.S c.N Z c.hq c.hF c.hR h0)

#print axioms lower_jet_at
#print axioms lower_factor_table
#print axioms indeterminate_factor

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
