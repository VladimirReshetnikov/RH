import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaSignedSampleJet

/-! The literal gamma mesh samples are scaled finite power series.
The central geometric ratio and the node-specific rate form a single base. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricPowerSeries

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SignedGammaWindowSelection (Grid)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralMomentReadback (amplitudeBody)
open SignedGammaGeometricAmplitudeBound (amplitude_as_geometric_row weightDenominator subst_weightDenominator)
open SignedGammaGeometricDifferences (rowBody row_at sample term)
open SignedGammaSignedSampleJet (signedSamples signed_sample_at)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply subst_radiusPoint)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum sum_multiply termsEqual)
open GaussianRationalHorner (qmul qmul_canonical subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalPowerAlgebra (power_composition power_product)
open GaussianRationalReciprocal (power powerF power_zero subst_power)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nodeBase (grid : Grid) (p j : PTm n) : PTm n :=
  let S := Grid.scalarAt grid.denominator (fstT p)
  qmul (radiusPoint S (succ S)) (power (sndT p) j)

def nodeScale (grid : Grid) (horizon : PTm 1) (x : PTm n) : PTm n :=
  let S := Grid.scalarAt grid.denominator x
  let K := Grid.scalarAt grid.order x
  let N := Grid.scalarAt horizon x
  radiusPoint (pw (Grid.scalarAt grid.scale x) K*pw S K*weightDenominator S N) one

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (b : PTm 1) (x : PTm n) :
    Syn.subst σ (Grid.scalarAt b x) = Grid.scalarAt b (Syn.subst σ x) := by
  simp only [Grid.scalarAt, Syn.subst_subst]

ipra_subst nodeBase [subst_scalarAt]
ipra_subst nodeScale [subst_scalarAt, pw, subst_ap2, subst_weightDenominator]

private def powerRow (f : PTm 2) : PTm 2 :=
  qmul (radiusPoint (inst2 f (var 0) (fstT (var 1))) one) (power (sndT (var 1)) (var 0))

def powerSeries (f : PTm 2) (N x b : PTm n) : PTm n := sum (powerRow f) N (pairT x b)

private theorem power_row_at (f : PTm 2) (i x b : PTm n) :
    Γ ⊢[PRAAx] inst2 (powerRow f) i (pairT x b) ≐
      qmul (radiusPoint (inst2 f i x) one) (power b i) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x b] (powerRow f) ≐ _
  simp only [powerRow,subst_qmul,subst_radiusPoint,subst_power,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,one,PTm.subst_succ,PTm.subst_zero]
  ipra_congr
    (qmul (radiusPoint (inst2 f (var 0) (var 1)) one) (power (var 2) (var 0)) : PTm 3)
    with [.eqRefl i,fst_pair x b,snd_pair x b]

private theorem term_at_node (grid : Grid) (horizon : PTm 1) (f : PTm 2) (p i j : PTm n)
    (hi : Γ ⊢[PRAAx] le i (Grid.scalarAt horizon (fstT p))) :
    let x := fstT p
    let F := amplitudeBody (geometricGrid grid horizon) f
    Γ ⊢[PRAAx] term F i p j zero ≐ qmul (nodeScale grid horizon x)
      (qmul (radiusPoint (inst2 f i x) one) (power (nodeBase grid p j) i)) := by
  intro x F
  let S := Grid.scalarAt grid.denominator x
  let K := Grid.scalarAt grid.order x
  let N := Grid.scalarAt horizon x
  let a := Grid.scalarAt grid.scale x
  let P := pw a K*pw S K*weightDenominator S N
  let C := nodeScale grid horizon x
  let q := radiusPoint (inst2 f i x) one
  let v := radiusPoint S (succ S)
  let u := sndT p
  let X := power (power u i) j
  let W := power v i
  let B := nodeBase grid p j
  have read := amplitude_as_geometric_row grid horizon f i x hi
  have scale : Γ ⊢[PRAAx] radiusPoint (inst2 f i x*pw a K*pw S K*weightDenominator S N) one ≐ qmul C q :=
    ((radius_multiply P one (inst2 f i x) one (le_refl one) (le_refl one)).eqTrans
      (radius_congr (by unfold P; ipra_ring) (one_mul one))).eqSymm
  have common : Γ ⊢[PRAAx] qmul W X ≐ power B i := by
    have swap : Γ ⊢[PRAAx] X ≐ power (power u j) i :=
      (power_composition u i j).eqTrans
        ((congrAp2 powerF (mul_comm i j) (.eqRefl u)).eqTrans (power_composition u j i).eqSymm)
    exact (qmul_congr (.eqRefl W) swap).eqTrans (power_product v (power u j) i).eqSymm
  let A := inst2 F i x
  have noDifference : Γ ⊢[PRAAx] term F i p j zero ≐ qmul A X :=
    (qmul_congr (.eqRefl _) (power_zero _)).eqTrans (qmul_one_right _ (qmul_canonical _ _))
  exact noDifference.eqTrans
    ((qmul_congr (read.eqTrans (qmul_congr scale (.eqRefl W))) (.eqRefl X)).eqTrans
      ((qmul_associative (qmul C q) W X).eqTrans
        ((qmul_congr (.eqRefl _) common).eqTrans (qmul_associative C q (power B i)))))

/-- Every literal unsigned sample is the original finite power series
at the mesh node, multiplied by the fixed normalization. -/
theorem sample_as_power_series (grid : Grid) (horizon : PTm 1) (f : PTm 2) (p j : PTm n) :
    let x := fstT p
    let N := Grid.scalarAt horizon x
    let F := amplitudeBody (geometricGrid grid horizon) f
    Γ ⊢[PRAAx] sample F p N j zero ≐
      qmul (nodeScale grid horizon x) (powerSeries f N x (nodeBase grid p j)) := by
  intro x N F
  let T := rowBody F
  let U := powerRow f
  let y := pairT p (pairT j zero)
  let b := nodeBase grid p j
  let c := nodeScale grid horizon x
  let z := pairT x b
  have rows : Γ ⊢[PRAAx] termsEqual T (multiplyBody U) N y (pairT c z) := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let p' := Syn.shift p
    let j' := Syn.shift j
    let x' := fstT p'
    let N' := Grid.scalarAt horizon x'
    let b' := nodeBase grid p' j'
    let c' := nodeScale grid horizon x'
    let y' := pairT p' (pairT j' zero)
    let z' := pairT x' b'
    let Δ := lt i N' :: Γ.map Fm.shift
    have read : Δ ⊢[PRAAx] inst2 T i y' ≐ term F i p' j' zero := row_at F p' i j' zero
    have align := term_at_node (Γ := Δ) grid horizon f p' i j' (le_of_lt Prf.hyp0)
    have back : Δ ⊢[PRAAx] qmul c' (qmul (radiusPoint (inst2 f i x') one) (power b' i)) ≐
        inst2 (multiplyBody U) i (pairT c' z') :=
      ((multiply_body_at U c' i z').eqTrans
        (qmul_congr (.eqRefl c') (power_row_at f i x' b'))).eqSymm
    simpa only [T,U,F,Δ,i,p',j',x',y',N',b',c',z',x,y,z,b,c,N,Syn.shift,
      subst_pairT,subst_fstT,subst_nodeBase,subst_nodeScale,subst_scalarAt,PTm.subst_zero]
      using read.eqTrans (align.eqTrans back)
  exact (GaussianRationalFiniteSum.sum_congr_bounded T (multiplyBody U) N y (pairT c z) rows).eqTrans
    (sum_multiply U c N z)

/-- The signed mesh entry is exactly the scaled difference of the two
finite series at the same combined base. -/
theorem signed_node_as_power_series (grid : Grid) (horizon : PTm 1) (fpos fneg : PTm 2)
    (p j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ (Grid.scalarAt grid.order (fstT p)))) :
    let x := fstT p
    let N := Grid.scalarAt horizon x
    let K := Grid.scalarAt grid.order x
    let g := geometricGrid grid horizon
    Γ ⊢[PRAAx] entry (signedSamples (amplitudeBody g fpos) (amplitudeBody g fneg) p N K) j ≐
      qmul (nodeScale grid horizon x)
        (qsub (powerSeries fpos N x (nodeBase grid p j)) (powerSeries fneg N x (nodeBase grid p j))) := by
  intro x N K g
  exact (signed_sample_at (amplitudeBody g fpos) (amplitudeBody g fneg) p N K j hj).eqTrans
    ((qsub_congr (sample_as_power_series grid horizon fpos p j)
      (sample_as_power_series grid horizon fneg p j)).eqTrans (multiplication_difference _ _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricPowerSeries
