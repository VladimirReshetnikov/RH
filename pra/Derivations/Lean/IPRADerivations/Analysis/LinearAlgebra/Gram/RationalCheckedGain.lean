import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftedEstimates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutGain

/-! # Pair gain for two independently checked cuts

The two tail widths are read from separate integral splittings. Each
equals the rank of the same difference, so both estimates apply at the
width computed from the nullity. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open RationalBlockMatrices (hcatMat subst_hcatMat)
open RationalGramFactors (disc subst_disc)
open RationalIndependentColumns (nullity rank_from_nullity selectedRank)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLocalQuotient (quotient)
open RationalMatrixAlgebra (matEq matMul identityMat subst_matEq subst_matMul subst_identityMat)
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D T I J τ σ : PTm n}
variable {P H U V f k j M N b m m' m'' : PTm n}

private theorem tail_width {X Y L t A B : PTm n}
    (size : Γ ⊢[PRAAx] m' ≐ m)
    (inv : Γ ⊢[PRAAx] matEq (matMul L (hcatMat X Y b t m') (t+m') b (t+m'))
      (identityMat (t+m')) (t+m') (t+m'))
    (cap : Γ ⊢[PRAAx] le (A*magnitude (disc H (hcatMat X Y b t m') b (t+m')))
      (B*denominatorOf (disc H (hcatMat X Y b t m') b (t+m')))) :
    Γ ⊢[PRAAx] matEq (matMul L (hcatMat X Y b t m) (t+m) b (t+m))
      (identityMat (t+m)) (t+m) (t+m) ⋏
      le (A*magnitude (disc H (hcatMat X Y b t m) b (t+m)))
        (B*denominatorOf (disc H (hcatMat X Y b t m) b (t+m))) := by
  ipra_rw [← size] using [subst_matEq,subst_matMul,subst_identityMat,subst_hcatMat,
    subst_magnitude,subst_denominatorOf,subst_disc]
  exact .andI inv cap

theorem Cut.estimates_at_rank (d : Cut n)
    (h : Γ ⊢[PRAAx] d.checked P H U V b m' D I τ T M N f)
    (rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m) :
    Γ ⊢[PRAAx] d.estimates H b m D I τ T M N f one := by
  have size := h.andE₂.andE₁.eqSymm.eqTrans rank
  have data := h.andE₂.andE₂.andE₂
  unfold estimates at data ⊢
  ipra_rcases data as ⟨hd,hi,scale,inv,hc,hu,hz⟩
  have t := tail_width size inv hz
  exact .andI hd (.andI hi (.andI scale (.andI t.andE₁ (.andI hc (.andI hu t.andE₂)))))

theorem checked_gain (d e : Cut n)
    (hf : Γ ⊢[PRAAx] le one f) (hk : Γ ⊢[PRAAx] le one k) (hm : Γ ⊢[PRAAx] le one M)
    (first : Γ ⊢[PRAAx] indexBound I σ)
    (second : Γ ⊢[PRAAx] indexBound J τ) :
    let b := two*f*k
    let u := monus k j*f
    let m := two*u
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq (metricGram P V b b) H b b) →
    (Γ ⊢[PRAAx] nullity P (matSub U V b b) b b ≐ two*f*j) →
    (Γ ⊢[PRAAx] d.checked P H U V b m' D I τ T M N f) →
    (Γ ⊢[PRAAx] e.checked P H U V b m'' D J σ T M N f) →
    (Γ ⊢[PRAAx] integerMatrix (quotient M (pairingDifference P H U V d.last e.last b m) m) m) →
    (Γ ⊢[PRAAx] gain D (d.gauge M N f) (e.gauge M N f) T (pw M u) (pw two u)) := by
  intro b u m sp pp sh ph hu hv ker left right localData
  have rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m := by
    refine (rank_from_nullity sp pp (Common.one_le_mul _ _ Common.one_le_two hf) ker).eqTrans ?_
    unfold m u
    ipra_ring
  exact cut_gain d e hf hk hm first second sp pp sh ph hu hv ker
    (d.estimates_at_rank left rank) (e.estimates_at_rank right rank)
    left.andE₂.andE₂.andE₁ right.andE₂.andE₂.andE₁
    (ker.eqSymm.eqTrans left.andE₁) (ker.eqSymm.eqTrans right.andE₁) localData

#print axioms Cut.estimates_at_rank
#print axioms checked_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants
