import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFactors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeConstantSums
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeBalancedRows

/-! # Inverse Hecke rows after a separate charge for the ramified factors

The auxiliary and ramified rows have zero finite charges. Their real
allowance covers one unit of logarithmic rounding plus the target
dimension times the far cutoff in each lift comparison.
For the remaining three families one may subtract their finite sums
from the lift row and test a single weighted comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.IntOrder (zle_congr)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Family Scale atIndex at_index balancedBudget balancedCharges
  bound combine combine_at constantFamily constant_arch constant_each constant_fees
  index_lt indexed of_balanced realAt row)
open TerminalDeterminantProduct (primeMajorant)

structure ResidualRows where
  norm : Family
  projection : Family
  pairing : Family

namespace ResidualRows

variable {Γ : List (Fm PTm 1)} (A : ResidualRows)

def inverse (K N : PTm 1) : InverseRows :=
  let C := constantFamily K N
  ⟨A.norm,A.projection,C,A.pairing,C⟩

def realSum (n : PTm 1) :=
  ZT.ofNat two*(A.norm.archSum n+A.projection.archSum n+A.pairing.archSum n)

def primeSum (n : PTm 1) :=
  let b := combine (combine (A.norm.feeSum n) (A.projection.feeSum n) one) (A.pairing.feeSum n) one
  combine b b one

theorem inverse_arch (K N n m : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq ((A.inverse K N).arch n m)
      (A.realSum n+ZT.ofNat (two*(two*n+num 5*m)*(K*N))) := by
  ipra_lc [inverse,InverseRows.arch,realSum,constant_arch,two]

theorem inverse_fees {k : ℕ} {Δ : List (Fm PTm k)} (K N n m : PTm 1) (p x : PTm k) :
    ZT.toZ Δ (((A.inverse K N).fees n m).val p x) = ZT.toZ Δ ((A.primeSum n).val p x) := by
  simp only [inverse,InverseRows.fees,primeSum,ZT.toZ_eq (combine_at _ _ _ _ _),
    ZT.toZ_add,ZT.toZ_mul,constant_fees]
  ring

private theorem real_allowance (K N n m v : PTm 1) (a h : ZT 1)
    (hv : Γ ⊢[PRAAx] le one v) (hm : Γ ⊢[PRAAx] le one m) (hN : Γ ⊢[PRAAx] le one N)
    (price : Γ ⊢[PRAAx] zle (a-ZT.ofNat K-ZT.ofNat (v*K*N)) (h+ZT.ofNat v*A.realSum n)) :
    Γ ⊢[PRAAx] zle a (h+ZT.ofNat v*(A.inverse K N).arch n m) := by
  have pos := Common.one_le_mul _ _ hv (Common.one_le_mul _ _ hm hN)
  ipra_zle zsl price + 𝔞 K*sl pos + 𝔞 (v*K*N)*sl hm +
    𝔞 (v*(num 4*n+num 8*m)*(K*N)) with
    𝔞 v*ZT.toZ_eq (A.inverse_arch K N n m)

private theorem prime_allowance (K N n m v L : PTm 1) (R C : ZB)
    (h : Γ ⊢[PRAAx] primeMajorant R (combine C (A.primeSum n) v) L) :
    Γ ⊢[PRAAx] primeMajorant R (combine C ((A.inverse K N).fees n m) v) L := by
  unfold primeMajorant
  ipra_enter [hi,hp]
  refine zle_congr rfl ?_ ((h.allOpen.wk.wk.impE hi).impE hp)
  simp only [ZT.toZ_eq (combine_at _ _ _ _ _),ZT.toZ_add,ZT.toZ_mul,inverse_fees]

def tests (s : Scale) (n β J P : PTm 1) :=
  A.norm.each s n (ZT.ofNat β-ZT.ofNat J) ⋏
  A.projection.each s n (ZT.ofNat β) ⋏
  A.pairing.each s n (ZT.ofNat (two*β+P))

def comparisonPrice (s : Scale) (f m b r β v : PTm 1) :=
  ZT.ofNat (atIndex v*(num 3*arch (atIndex (s.U*s.F)) (atIndex f)
    (atIndex m) (atIndex b)+atIndex r*atIndex β))

def parts (s : Scale) (N : PTm 1) (h : ZT 1) (C : ZB) : Parts :=
  ⟨h,C,A.inverse s.index.K (atIndex N)⟩

theorem parts_of_rows (s : Scale) (a R : ZB) (f m b N r β n J P v : PTm 1) (h : ZT 1) (C : ZB)
    (hv : Γ ⊢[PRAAx] le one v) (hN : Γ ⊢[PRAAx] le one N)
    (rows : indexed Γ m ⊢[PRAAx] A.tests s.index (atIndex n) (atIndex β) (atIndex J) (atIndex P))
    (cmp : indexed Γ m ⊢[PRAAx] bound s.index h C (comparisonPrice s f m b r β v))
    (real : indexed Γ m ⊢[PRAAx] zle
      (realAt a-ZT.ofNat s.index.K-ZT.ofNat (atIndex v*s.index.K*atIndex N))
      (h+ZT.ofNat (atIndex v)*A.realSum (atIndex n)))
    (finite : indexed Γ m ⊢[PRAAx] primeMajorant (row R one)
      (combine C (A.primeSum (atIndex n)) (atIndex v)) s.index.N) :
    indexed Γ m ⊢[PRAAx] (A.parts s N h C).tests s a R (s.U*s.F) f m b N r β n J P v := by
  have pos {y : PTm 1} (hy : Γ ⊢[PRAAx] le one y) :
      indexed Γ m ⊢[PRAAx] le one (atIndex y) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index m hy
  have hm : indexed Γ m ⊢[PRAAx] le one (atIndex m) := le_trans (Common.one_le_succ _) (index_lt m)
  refine .andI cmp (.andI ?_ (.andI
    (A.real_allowance _ _ _ _ _ _ _ (pos hv) hm (pos hN) real)
    (A.prime_allowance _ _ _ _ _ _ _ _ finite)))
  have time : atIndex (s.U*s.F) = s.index.U*s.index.F := PTm.subst_mul _ _ _
  rw [time]
  refine .andI rows.andE₁ (.andI rows.andE₂.andE₁ (.andI (constant_each _ _ _) ?_))
  exact .andI rows.andE₂.andE₂ (constant_each _ _ _)

/-- N is the far cutoff. The two constant families pay for 1 + vN
in real units, so the comparison can carry additional finite charges. -/
def adjusted (s : Scale) (a : ZB) (N n v : PTm 1) :=
  realAt a-ZT.ofNat s.index.K-ZT.ofNat (atIndex v*s.index.K*atIndex N)-
    ZT.ofNat (atIndex v)*A.realSum (atIndex n)

def balancedParts (s : Scale) (a R : ZB) (N n v : PTm 1) :=
  A.parts s N (A.adjusted s a N n v)
    (balancedCharges (row R one) (A.primeSum (atIndex n)) (atIndex v))

/-- The lift row R stays fixed. The comparison subtracts the three
inverse families at the real place and at each prime. -/
theorem parts_of_balance (s : Scale) (a R : ZB) (f m b N r β n J P v : PTm 1)
    (hv : Γ ⊢[PRAAx] le one v) (hN : Γ ⊢[PRAAx] le one N)
    (rows : indexed Γ m ⊢[PRAAx] A.tests s.index (atIndex n) (atIndex β) (atIndex J) (atIndex P))
    (h : indexed Γ m ⊢[PRAAx] balancedBudget s.index (A.adjusted s a N n v)
      (row R one) (A.primeSum (atIndex n)) (atIndex v) (comparisonPrice s f m b r β v)) :
    indexed Γ m ⊢[PRAAx] (A.balancedParts s a R N n v).tests s a R
      (s.U*s.F) f m b N r β n J P v := by
  have cmp := of_balanced h
  refine A.parts_of_rows s a R f m b N r β n J P v (A.adjusted s a N n v) _
    hv hN rows cmp.andE₁ ?_ cmp.andE₂.andE₂
  ipra_zle [adjusted] 0

#print axioms inverse_arch
#print axioms inverse_fees
#print axioms parts_of_rows
#print axioms parts_of_balance

end ResidualRows
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
