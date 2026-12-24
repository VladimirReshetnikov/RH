import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeDigitCharge
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.Foundations.GeneratedModels.WeightedCutoff
import IPRADerivations.Foundations.HistogramMultiplicity

/-! # An explicit cutoff for finite families of primes

For primes at most X ≤ 2^L, each repeated at most r times, a budget
of 12 r L covers twice the aggregate charge. The selection test may
distinguish different occurrences of the same prime. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder (binary_length_eq_clog)
open LeanProofs.IPRA.Foundations
open FamilyComposition (mapFamily map_family_at)
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count subst_count sum_le_of_count_le)
open WeightedSelection (base mark weight denominator splitAt weight_cutoff)

structure Family (D : PRAModel) (x : D.V) (U g : PTm 2) (N z y X r : PTm 1) : Prop where
  prime : ∀ i, lt i N ∈ theory D x → Primes.prime (inst2 g i y) ∈ theory D x
  small : ∀ i, lt i N ∈ theory D x → le (inst2 g i y) X ∈ theory D x
  divisor : ∀ i, lt i N ∈ theory D x → (inst2 (base U) i z ≐ pred (inst2 g i y)) ∈ theory D x
  cap : ∀ p, lt p (succ X) ∈ theory D x → le (count g N y p) r ∈ theory D x

variable {D : PRAModel} {x : D.V} {U g : PTm 2} {N z y X r L T i S w : PTm 1}

theorem Family.budget (h : Family D x U g N z y X r)
    (size : le X (pw two L) ∈ theory D x) (width : le (num 12*r*L) T ∈ theory D x) :
    le (two * ap2 (sumF (mapFamily charge g)) N (pairT (fact X) y)) (X*T) ∈ theory D x := by
  have fit := (bounded_iff D x (lt (inst2 g (var 0) (Syn.shift y))
    (Syn.shift (succ X))) trivial N).mpr (by
      simp only [subst_lt,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact fun j hj => ipra_fact [a := h.small j hj] => Common.lt_succ_of_le a)
  have cap := (bounded_iff D x (le (count g (Syn.shift N) (Syn.shift y) (var 0))
    (Syn.shift r)) trivial (succ X)).mpr (by
      simpa only [subst_le,subst_count,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.cap)
  ipra_derive [fit,cap,size,width]
  have b := le_trans (sum_le_of_count_le charge g _ _ (fact X) _ _ fit cap)
    (mul_le_mul_left r (total_of_le size))
  ipra_le 2 * sl b + 𝔞 X * sl width

theorem Family.cost (F : PTm 2) (h : Family D x U g N z y X r) (hi : lt i N ∈ theory D x) :
    le (mark F i z * X * binaryLength (inst2 g i y))
      (inst2 (base U) i z * inst2 (mapFamily charge g) i (pairT (fact X) y)) ∈ theory D x := by
  ipra_derive [hp := h.prime i hi,hX := h.small i hi,hd := h.divisor i hi]
  ipra_rw [hd,map_family_at]
  unfold mark
  ipra_le! with [Common.eqb_le_one (inst2 F i z) zero,point_charge hp hX]

theorem Family.cutoff (F : PTm 2) (H : PTm 3) (h : Family D x U g N z y X r)
    (pos : le one (X*T) ∈ theory D x)
    (size : le X (pw two L) ∈ theory D x) (width : le (num 12*r*L) T ∈ theory D x)
    (seed : ∀ b, le one b ∈ theory D x → le b T ∈ theory D x →
      le S (inst3 H zero b w) ∈ theory D x)
    (split : ∀ j, lt j N ∈ theory D x → ∀ b, le one b ∈ theory D x → le b T ∈ theory D x →
      splitAt U F H z w j b (binaryLength (inst2 g j y)) ∈ theory D x) :
    le (S * weight U F N z) (two * denominator U N z * inst3 H N T w) ∈ theory D x := by
  refine weight_cutoff U F _ H (fun j => binaryLength (inst2 g j y)) pos (h.budget size width)
    seed ?_ (fun _ hj => h.cost F hj) split
  intro j hj
  ipra_derive [hp := h.prime j hj]
  exact le_congr (.eqRefl _) (binary_length_eq_clog _).eqSymm (DyadicGain.clog_pos hp.andE₁)

#print axioms Family.budget
#print axioms Family.cost
#print axioms Family.cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
