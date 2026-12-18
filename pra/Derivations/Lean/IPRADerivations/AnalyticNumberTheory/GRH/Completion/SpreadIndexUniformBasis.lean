import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformGraph
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaBasisPlaces
import IPRADerivations.Analysis.Polynomials.Products.RationalPrescribedWeight

/-! # Local graph estimates for both selected blocks

The two packet tables use the same basis, support addresses and
measurement. The scalar correction of each selected block is applied
after the graph change. All auxiliary weights are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 13600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalConstantMatrix (segment)
open RationalDivision (divide reciprocal reciprocal_nonzero)
open RationalGraphColumns (S changeTable)
open RationalIntegralColumns (weightedTail)
open RationalLocalClearing (Readout)
open RationalMatrixAlgebra (matMul)
open RationalPrimeValuation (nonzero)
open RationalWeightedLocal (weightLe reciprocal_weight split_reciprocal coefficients)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeSample (basisPackets subst_basisPackets basis_supports basis_auxiliary templates
  fixed fixedBlock auxiliary_fixed fixed_gamma polynomial)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {t : Readout n}
variable {p q x B b R L order y X Y : PTm n}

theorem ThetaWeights.uniform_side (v : ThetaWeights n) (a : Data 1) (cut r o P : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x)) (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (target : Γ ⊢[PRAAx] t.checks U p R L (scalarAt a.support x) order y)
    (inv : Γ ⊢[PRAAx] t.inverseBound p b (scalarAt a.support x))
    (stored : Γ ⊢[PRAAx] stores (scalarAt cut x) (scalarAt o x)
      (segment B (scalarAt a.support x) (scalarAt r x) (pred (scalarAt a.degree x))))
    (act : Γ ⊢[PRAAx] templates p v.response v.group (scalarAt cut x) (scalarAt a.degree x)
      (scalarAt P x) (scalarAt a.classes x) (scalarAt a.coordinates x)
      (scalarAt a.group x) (scalarAt a.support x))
    (cost : Γ ⊢[PRAAx] weightLe p (multiply v.filling (v.projectedWeight b)) q)
    (extra : Γ ⊢[PRAAx] v.extraBounds a cut r P p x) :
    let D := atInput (fixed (a.withBasis r o) cut r) x
    let k := scalarAt r x
    let A := scalarAt (fixedBlock (a.withBasis r o) cut r
      (basisPackets P a.classes a.columns a.support r o)) x
    let W := matMul R B L (scalarAt a.support x) k
    Γ ⊢[PRAAx] weightedTail p v.extra A D.rowCount k D.columnCount D.entryDegree ⋏
      weightedTail p q (changeTable A (S W L k) D.rowCount k k D.entryDegree)
        D.rowCount zero k D.entryDegree := by
  intro D k A W
  let H := basisPackets P a.classes a.columns a.support r o
  have aux : Γ ⊢[PRAAx] v.extraBounds (a.withBasis r o) cut r H p x := by
    refine .andI extra.andE₁ ?_
    simpa only [Data.withBasis,H,scalarAt,subst_basisPackets] using
      basis_auxiliary (scalarAt a.support x) (scalarAt o x) extra.andE₂
  have sel : Γ ⊢[PRAAx] v.supports (a.withBasis r o) cut r H p q W L x b := by
    refine .andI cost ?_
    simpa only [Data.withBasis,H,W,k,scalarAt,subst_basisPackets] using
      basis_supports hp hm hk hr act stored target inv
  exact .andI (auxiliary_fixed (a.withBasis r o) cut r H x hp hm hh aux.andE₁ aux.andE₂)
    (v.changed_fixed (a.withBasis r o) cut r H hp hh hr aux
      (v.classes_of_supports (a.withBasis r o) cut r H hp hm hk hr sel))

theorem ThetaCosts.uniform_basis (u : ThetaCosts n) (a : Data 1) (cut r o : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (fixed (a.withBasis r o) cut r).modulus x) (scalarAt a.degree x))
    (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x)) (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (target : Γ ⊢[PRAAx] t.checks U p R L (scalarAt a.support x) order y)
    (inv : Γ ⊢[PRAAx] t.inverseBound p b (scalarAt a.support x))
    (stored : Γ ⊢[PRAAx] stores (scalarAt cut x) (scalarAt o x)
      (segment B (scalarAt a.support x) (scalarAt r x) (pred (scalarAt a.degree x))))
    (actL : Γ ⊢[PRAAx] templates p u.left.response u.left.group (scalarAt cut x)
      (scalarAt a.degree x) (scalarAt a.conjugate x) (scalarAt a.classes x) (scalarAt a.coordinates x)
      (scalarAt a.group x) (scalarAt a.support x))
    (actR : Γ ⊢[PRAAx] templates p u.right.response u.right.group (scalarAt cut x)
      (scalarAt a.degree x) (scalarAt a.original x) (scalarAt a.classes x) (scalarAt a.coordinates x)
      (scalarAt a.group x) (scalarAt a.support x))
    (left : Γ ⊢[PRAAx] u.left.extraBounds a cut r a.conjugate p x ⋏ nonzero u.left.extra)
    (right : Γ ⊢[PRAAx] u.right.extraBounds a cut r a.original p x ⋏ nonzero u.right.extra)
    (g : Γ ⊢[PRAAx] coefficients p u.gamma (polynomial (scalarAt cut x) (scalarAt a.gamma x))
      (scalarAt a.degree x))
    (vol : Γ ⊢[PRAAx] uniformVolume (atInput (fixed (a.withBasis r o) cut r) x) X Y (scalarAt r x))
    (hx : Γ ⊢[PRAAx] nonzero X) (hy : Γ ⊢[PRAAx] nonzero Y)
    (cx : Γ ⊢[PRAAx] weightLe p (multiply u.left.filling (u.left.projectedWeight b))
      (divide q (reciprocal X)))
    (cy : Γ ⊢[PRAAx] weightLe p (multiply u.right.filling (u.right.projectedWeight b))
      (divide q (reciprocal Y))) :
    let D := atInput (fixed (a.withBasis r o) cut r) x
    let k := scalarAt r x
    let W := matMul R B L (scalarAt a.support x) k
    let d := inst2 (Changes.degree (a.withBasis r o)) p x
    Γ ⊢[PRAAx] (uniformData D X Y k d u.left.extra).clears D p q W L k := by
  intro D k W d
  have c := u.left.uniform_side (q := divide q (reciprocal X)) a cut r o a.conjugate
    hp hm hh hk hr target inv stored actL cx left.andE₁
  have e := u.right.uniform_side (q := divide q (reciprocal Y)) a cut r o a.original
    hp hm hh hk hr target inv stored actR cy right.andE₁
  exact uniform_graph (q := q) (W := W) (L := L) (k := k) (x := X) (y := Y)
    (b := u.right.extra) (g := u.gamma) (u := reciprocal X) (v := reciprocal Y) (c := u.left.extra)
    D d hp hm hf (Frames.fits (a.withBasis r o) p x hm)
    (Frames.fixed_width (a.withBasis r o) cut r p x)
    hr left.andE₂ (split_reciprocal u.left.extra right.andE₂) c.andE₁ e.andE₁
    (fixed_gamma (a.withBasis r o) cut r x g) vol (reciprocal_nonzero _ hx) (reciprocal_weight hp hx)
    (reciprocal_nonzero _ hy) (reciprocal_weight hp hy) c.andE₂ e.andE₂

#print axioms ThetaWeights.uniform_side
#print axioms ThetaCosts.uniform_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
