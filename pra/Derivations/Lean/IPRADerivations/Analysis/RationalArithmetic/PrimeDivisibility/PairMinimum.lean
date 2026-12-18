import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductValues
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDotBound
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SignedUniform

/-! # A pair of factors of valuation at most the average

Select the index of least valuation in the pointwise product. Compare
its valuation against the two separate products without extracting
roots or dividing by the family size. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalPrimeValuation (nonzero value subst_value value_multiply congr_value)
open RationalPrimeValuationOrder (minValScan subst_minValScan minValScan_bound minValScan_min)
open RationalSignedPairing (dotBody dot_at)
open SignedBlocks (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N x y i : PTm n} {f g : PTm 2}

theorem paired_floor {H : ZT n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      zle (H.subst (fun j => var j.succ))
        (value (Syn.shift p) (inst2 f (var 0) (Syn.shift x)) +
         value (Syn.shift p) (inst2 g (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat N * H) (total f p N x + total g p N y) := by
  suffices a : Γ ⊢[PRAAx] zle
      (ZT.ofNat one * (-(values f)).sum N (pairT p x) +
       ZT.ofNat one * (-(values g)).sum N (pairT p y)) (ZT.ofNat N * (-H)) by
    unfold total
    ipra_zle zsl a with ZB.toZ_sum_neg (Γ := Γ) (values f) N (pairT p x) +
      ZB.toZ_sum_neg (Γ := Γ) (values g) N (pairT p y)
  apply SignedUniform.paired
  ipra_enter [hi] using [subst_pairT,ZB.subst_val,subst_zle]
  change _ ⊢[PRAAx] zle
    (ZT.ofNat one * (-((values f).val (var 0) (pairT (Syn.shift p) (Syn.shift x)))) +
     ZT.ofNat one * (-((values g).val (var 0) (pairT (Syn.shift p) (Syn.shift y)))))
    (-(H.subst (fun j => var j.succ)))
  have low := h.allOpen.wk.impE hi
  ipra_zle zsl low with ZT.toZ_eq (values_at f (Syn.shift p) (Syn.shift x) (var 0)) +
    ZT.toZ_eq (values_at g (Syn.shift p) (Syn.shift y) (var 0))

def pairMinimum (f g : PTm 2) (p N x y : PTm n) :=
  minValScan (dotBody f g) p N (pairT x y)

ipra_subst pairMinimum [subst_minValScan,subst_pairT]

variable (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] le one N)
  (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)

include hp hf hg

private theorem dot_value (hi : Γ ⊢[PRAAx] lt i N) :
    let a := inst2 f i x
    let b := inst2 g i y
    let d := inst2 (dotBody f g) i (pairT x y)
    Γ ⊢[PRAAx] nonzero d ⋏ ZT.eq (value p d) (value p a + value p b) := by
  have t := value_multiply p _ _ hp (regular_at hf hi) (regular_at hg hi)
  have e := congr_value p _ _ hp t.andE₁ (rationalEq_of_eq (dot_at f g x y i))
  exact .andI e.andE₁ (ZT.derive ((ZT.toZ_eq e.andE₂).trans (ZT.toZ_eq t.andE₂)))

include hn

theorem pair_minimal (hi : Γ ⊢[PRAAx] lt i N) :
    let j := pairMinimum f g p N x y
    Γ ⊢[PRAAx] zle (value p (multiply (inst2 f j x) (inst2 g j y)))
      (value p (inst2 f i x) + value p (inst2 g i y)) := by
  have hj := minValScan_bound (dotBody f g) p N (pairT x y) hn
  have d := dot_value hp hf hg hi
  have e := dot_value hp hf hg hj
  have u := value_multiply _ _ _ hp (regular_at hf hj) (regular_at hg hj)
  have c := minValScan_min _ _ _ _ _ e.andE₁ hi d.andE₁
  unfold pairMinimum
  ipra_zle zsl c with -ZT.toZ_eq d.andE₂ + ZT.toZ_eq e.andE₂ - ZT.toZ_eq u.andE₂

theorem pair_average :
    let j := pairMinimum f g p N x y
    let a := multiply (inst2 f j x) (inst2 g j y)
    Γ ⊢[PRAAx] lt j N ⋏ nonzero a ⋏
      zle (ZT.ofNat N * value p a) (total f p N x + total g p N y) := by
  have hj := minValScan_bound (dotBody f g) p N (pairT x y) hn
  have u := value_multiply _ _ _ hp (regular_at hf hj) (regular_at hg hj)
  refine .andI hj (.andI u.andE₁ (paired_floor ?_))
  ipra_enter [hi] with [hp,hn,hf,hg] using [subst_prime,subst_regular,subst_zle,
    subst_inst2,subst_multiply,subst_value,subst_pairMinimum]
  exact pair_minimal hp hn hf hg hi

#print axioms paired_floor
#print axioms pair_minimal
#print axioms pair_average

end LeanProofs.IPRA.Analysis.RationalProductValues
