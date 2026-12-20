import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorNormSegment
import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalLattice
import IPRADerivations.Core.BinderTactics

/-! Read the exact padded detector sample both at a reflected tag
and at a fine node on the original detector refinement. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalReciprocalLattice (timeIndex sourceData subst_timeIndex subst_sourceData)
open RationalAlgebra (add_congr)
open RationalArithmetic (add subst_add)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (embedBody embed_congr)
open RationalSumAdditivity (added_term)
open RationalSumConstants (constantBody term_constant)
open TwistThetaDetectorNormSegment (body packet)
open GaussianWeightedNormRoots (lower subst_lower)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaRefinedPanelQuadrature (fineBody fineValue fine_value_at refinementData subst_refinementData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst packet [subst_refinementData, subst_fraction]

def sample (f : PTm 2) (N prime u v k p x z H : PTm n) : PTm n :=
  embed (add (lower (thetaSum f N (succ prime) u v k p x z) v u H) (fraction two H))

ipra_subst sample [subst_embed, subst_add, subst_lower, subst_thetaSum, subst_fraction]

def tagData (P V A N S prime k q x z H : PTm n) : PTm n :=
  pairT (pairT P (sourceData V A N))
    (pairT (pairT S prime) (pairT (pairT k q) (pairT (pairT x z) H)))

ipra_subst tagData [subst_sourceData]

def tagBody (f : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  let t := sndT d
  let s := sndT (var 1)
  let r := fstT s
  let clocks := fstT (sndT s)
  let named := sndT (sndT s)
  let input := fstT named
  let V := fstT t
  let A := fstT (sndT t)
  let N := sndT (sndT t)
  sample f (fstT r) (sndT r) V (fstT d*timeIndex A N (var 0))
    (fstT clocks) (sndT clocks) (fstT input) (sndT input) (sndT named)

theorem tag_at (f : PTm 2) (P V A N S prime k q x z H i : PTm n) :
    Γ ⊢[PRAAx] inst2 (tagBody f) i (tagData P V A N S prime k q x z H) ≐
      sample f S prime V (P*timeIndex A N i) k q x z H := by
  let packet := tagData P V A N S prime k q x z H
  let d := fstT packet
  let t := sndT d
  let s := sndT packet
  let r := fstT s
  let clocks := fstT (sndT s)
  let named := sndT (sndT s)
  let input := fstT named
  have hP : Γ ⊢[PRAAx] fstT d ≐ P := by ipra_pair_simp using [d, packet, tagData]
  have hV : Γ ⊢[PRAAx] fstT t ≐ V := by ipra_pair_simp using [t, d, packet, tagData, sourceData]
  have hA : Γ ⊢[PRAAx] fstT (sndT t) ≐ A := by ipra_pair_simp using [t, d, packet, tagData, sourceData]
  have hN : Γ ⊢[PRAAx] sndT (sndT t) ≐ N := by ipra_pair_simp using [t, d, packet, tagData, sourceData]
  have hS : Γ ⊢[PRAAx] fstT r ≐ S := by ipra_pair_simp using [r, s, packet, tagData]
  have hp : Γ ⊢[PRAAx] sndT r ≐ prime := by ipra_pair_simp using [r, s, packet, tagData]
  have hk : Γ ⊢[PRAAx] fstT clocks ≐ k := by ipra_pair_simp using [clocks, s, packet, tagData]
  have hq : Γ ⊢[PRAAx] sndT clocks ≐ q := by ipra_pair_simp using [clocks, s, packet, tagData]
  have hx : Γ ⊢[PRAAx] fstT input ≐ x := by ipra_pair_simp using [input, named, s, packet, tagData]
  have hz : Γ ⊢[PRAAx] sndT input ≐ z := by ipra_pair_simp using [input, named, s, packet, tagData]
  have hH : Γ ⊢[PRAAx] sndT named ≐ H := by ipra_pair_simp using [named, s, packet, tagData]
  have time : Γ ⊢[PRAAx] fstT d*timeIndex (fstT (sndT t)) (sndT (sndT t)) i ≐ P*timeIndex A N i := by
    ipra_congr (var 0*timeIndex (var 1) (var 2) (var 3) : PTm 4) with [hP, hA, hN, .eqRefl i]
  simp only [tagBody, inst2, subst_sample, subst_timeIndex, subst_fstT, subst_sndT, PTm.subst_mul,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] sample f (fstT r) (sndT r) (fstT t) (fstT d*timeIndex (fstT (sndT t)) (sndT (sndT t)) i)
    (fstT clocks) (sndT clocks) (fstT input) (sndT input) (sndT named) ≐ _
  ipra_congr (sample f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [hS, hp, hV, time, hk, hq, hx, hz, hH]

theorem fine_at (f : PTm 2) (N prime K T R j p x z H a i : PTm n) :
    Γ ⊢[PRAAx] inst2 (embedBody (body f)) i (packet N prime K T R j p x z H a) ≐
      sample f N prime (K*R+(a+i)) ((T*K)*R) j p x z H := by
  let d := refinementData N prime K (T*K) R j p x z H
  let e := fraction two H
  have read := (added_term (Γ := Γ) (offB (fineBody f)) constantBody i (pairT a d) e).eqTrans
    (add_congr ((offset_at (fineBody f) a i d).eqTrans (fine_value_at f (a+i) N prime K (T*K) R j p x z H))
      (by rw [term_constant]; exact .eqRefl e))
  simpa only [embedBody, inst2, subst_embed, RationalFiniteSum.term, body, packet, d, e, sample, fineValue] using embed_congr read

#print axioms tag_at
#print axioms fine_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorRows
