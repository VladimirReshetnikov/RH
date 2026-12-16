import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairWitness

/-! # Cover all contributing matrix pairs by local witnesses

The witness condition does not involve the clearing multiplier
or the denominator of the final total. It is vacuous off the mask. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8900

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
  (data subst_data subst_multiplier)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalMetricTraceInequalities (subst_hsInner)
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalArithmetic (subst_multiply)
open RationalArgmin (subst_rationalLE)
open RationalClearedSums (subst_splitMass)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : PairData} {mixed : Bool} {tag X : PTm 2}
variable {H s N P t g J x z y i j k : PTm n}

def hits (p : PairData) (mixed : Bool) (tag X : PTm 2) (H s N P t g J x z y i j k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    active mixed (inst2 tag (Syn.shift k) (Syn.shift z)) (Syn.shift j) ⟶
    inst2 tag (var 0) (Syn.shift z) ≐ Syn.shift j ⟶
    (Syn.shift g ≐ zero ⋎ (le (Syn.shift g) one ⋏
      p.witness (Syn.shift H) (inst2 X (Syn.shift k) (Syn.shift y)) (inst2 X (var 0) (Syn.shift y))
        (Syn.shift s) (Syn.shift P) (Syn.shift t) (Syn.shift J) (Syn.shift x)
        (Syn.shift i) (Syn.shift j) (Syn.shift k) (var 0))))

def covered (p : PairData) (mixed : Bool) (tag X : PTm 2) (H s N P t g J x z y i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ p.hits mixed tag X (Syn.shift H) (Syn.shift s)
    (Syn.shift N) (Syn.shift P) (Syn.shift t) (Syn.shift g) (Syn.shift J) (Syn.shift x)
    (Syn.shift z) (Syn.shift y) (Syn.shift i) (Syn.shift j) (var 0))

ipra_subst hits [Syn.shift_subst,Syn.subst_shift,subst_active]
ipra_subst covered [Syn.shift_subst,Syn.subst_shift]

theorem row_of_hits (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (Q : PTm n) (h : Γ ⊢[PRAAx] p.hits mixed tag X H s N P t g J x z y i j k) :
    Γ ⊢[PRAAx] activeRow mixed tag X p.left p.right (available p.out p.piece p.rates.weights)
      H H s N J x x z y (address i j x x (data J P Q t x)) (g * (p.rates.multiplier J P x * Q)) j k := by
  unfold activeRow
  ipra_enter [hm,left,right] with [hs,hp] using [subst_symmetric,subst_positivePivots,subst_active,
    subst_hsInner,subst_rationalLE,subst_multiply,subst_natCode,subst_inst2,subst_address,subst_data,
    subst_splitMass,subst_multiplier]
  have test := (((h.allOpen.wk.wk.wk.impE hm).impE left).impE right)
  ipra_rcases test as off | ⟨mask,hit⟩ with [hs,hp]
  · exact p.masked_out _ _ _ _ _ _ _ _ _ _ _ _ _ off
  exact of_witness hs hp _ mask hit

theorem pairs_of_covered (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (Q : PTm n) (h : Γ ⊢[PRAAx] p.covered mixed tag X H s N P t g J x z y i j) :
    Γ ⊢[PRAAx] activePairs mixed tag X p.left p.right (available p.out p.piece p.rates.weights)
      H H s N J x x z y (address i j x x (data J P Q t x)) (g * (p.rates.multiplier J P x * Q)) j := by
  unfold activePairs
  ipra_enter [hk] with [hs,hp] using [subst_symmetric,subst_positivePivots,subst_activeRow,subst_address,
    subst_data,subst_multiplier]
  exact row_of_hits hs hp _ (h.allOpen.wk.impE hk)

#print axioms pairs_of_covered

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
