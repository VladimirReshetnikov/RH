import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDualInversion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnitProbe

/-! Testing the Fourier pairing on a single free digit recovers
the corresponding entry of an arbitrary tuple. Thus every
annihilator vanishes at each omitted support position. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem probe_pair (D : PTm 3) (p N s m u a t r c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt t s)
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N) :
    let z := shapeData N s m u
    (Γ ⊢[PRAAx] le m (inst3 D r c (pairT t z))) →
    (Γ ⊢[PRAAx] tracePair p N s a (layout (complement D) p N s (probeWord p N s t r c) z) ≐
      cell p N a t r c) := by
  intro z high
  refine (at_one_point _ _ _ _ _ _ _ _ (cell p N a t r c) hp ht hr hc ?_).eqTrans
    (Euler.rem_small hp (Euler.rem_lt hp _))
  unfold z at high
  unfold onePoint placePoint rowPoint z
  ipra_enter [hl,hi,hj] with [hp,hr,hc,high] using [subst_layout,subst_probeWord,subst_shapeData,subst_cell]
  have e := unit_probe D _ _ _ _ _ _ _ _ _ _ _ hp hr hc hl hi hj high
  exact (congrMul (.eqRefl _) e).eqTrans (select_entry _ _ _ _ _ _ _ _ _ hr hc hi hj)

theorem omitted_zero (D : PTm 3) (p N s m u a t r c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt t s)
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N) :
    let z := shapeData N s m u
    (Γ ⊢[PRAAx] annihilates (complement D) p N s (capacity N s) a z) →
    (Γ ⊢[PRAAx] le m (inst3 D r c (pairT t z))) →
    (Γ ⊢[PRAAx] cell p N a t r c ≐ zero) := by
  intro z h high
  refine (probe_pair D p N s m u a t r c hp ht hr hc high).eqSymm.eqTrans ?_
  ipra_specialize h at (probeWord p N s t r c) as e using [annihilates,subst_tracePair,subst_layout]
  exact e.impE (unit_lt _ _ _ hp)

#print axioms probe_pair
#print axioms omitted_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
