import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareBoxPrefixWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareFactorBoxSurrogate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistReciprocalEnvelope
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNamedQuadProductApproximation

/-!
# Sampling error for the original square-pair reciprocal weight

The named equality on occupied addresses compares the original
pair sample to a separable product of four raw samples at the same
clock. The original and factorized clocks are never identified without
paying the numerical error.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareBoxSampleError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerPositiveScalingConstant (nameF name_regular inverseF inverse_regular inverseData)
open GaussianNamedQuadProductApproximation (sample_error_of_cross cost)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open TwistSquareDirichletChart (pairNumerator prefixNumerator)
open TwistSquarePairReciprocalWeights (pairF pairData)
open TwistSquareBoxPrefixWeights (occupied_prefix_weight)
open TwistSquarePairBox (boxSize scaleAt commonAt leftAt rightAt)
open TwistSquarePairIndex (pairSize backward leftIndex rightIndex)
open TwistSquareFactorBoxMajorant (productRows product_row_at boxData)
open TwistSquareFactorBoxSurrogate (pairBody uniform_surrogate_distance)
open TwistSquareFactorBoxDiscrepancy (occupiedDistance)
open TwistReciprocalEnvelope (reciprocalRows reciprocalData)
open GaussianGammaEulerHeadShift (shifted)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairSample (p k N i : PTm n) : PTm n :=
  ap2 pairF p (pairData (pairNumerator k) (two*k) (leftIndex N i) (rightIndex N i))

def pairRows : PTm 2 :=
  pairSample (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def pairParam (p k N : PTm n) : PTm n := pairT p (pairT k N)

def scaleParameter (k s : PTm n) : PTm n :=
  GaussianEulerPositiveScalingConstant.data (pairNumerator k) (two*k) s one

def scaleRows : PTm 2 :=
  ap2 nameF (fstT (var 1)) (scaleParameter (sndT (var 1)) (succ (var 0)))

def factorParameter (k a : PTm n) : PTm n := inverseData (shifted prefixNumerator (two*k)) (two*k) a one
def factorData (p k : PTm n) : PTm n := reciprocalData p prefixNumerator one (two*k) k
def surrogateParam (p k N : PTm n) : PTm n := boxData (two*N) (pairT p k) (factorData p k)

def rowCost (k N j : PTm n) : PTm n :=
  let B := two*N
  two+cost nameF inverseF inverseF inverseF (scaleParameter k (scaleAt B j))
    (factorParameter k (commonAt B j)) (factorParameter k (leftAt B j)) (factorParameter k (rightAt B j))

def costRows : PTm 2 := rowCost (fstT (var 1)) (sndT (var 1)) (var 0)

ipra_subst pairSample
ipra_subst pairParam
ipra_subst scaleParameter
ipra_subst factorParameter
ipra_subst factorData
ipra_subst surrogateParam
ipra_subst rowCost [GaussianNamedQuadProductApproximation.subst_cost]

private theorem singleton_vec (x : PTm n) : (fun _ : Fin 1 => x) = ![x] := by
  funext j
  fin_cases j
  rfl

theorem pair_at (p k N i : PTm n) :
    Γ ⊢[PRAAx] inst2 pairRows i (pairParam p k N) ≐ pairSample p k N i := by
  let x := pairParam p k N
  have hs := snd_pair (Γ := Γ) p (pairT k N)
  have read := Prf.eqCongr (Γ := Γ) (pairSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
    (σ := ![fstT x, fstT (sndT x), sndT (sndT x), i]) (σ' := ![p,k,N,i])
    (fun j => by
      fin_cases j
      · exact fst_pair p (pairT k N)
      · exact (congrFst hs).eqTrans (fst_pair k N)
      · exact (congrSnd hs).eqTrans (snd_pair k N)
      · exact .eqRefl i)
  simpa [pairRows, x, pairParam, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using read

theorem scale_at (p k i : PTm n) :
    Γ ⊢[PRAAx] inst2 scaleRows i (pairT p k) ≐ ap2 nameF p (scaleParameter k (succ i)) := by
  simpa [scaleRows, inst2, inst3, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using
    congrInst3 (ap2 nameF (var 0) (scaleParameter (var 1) (succ (var 2))))
      (fst_pair (Γ := Γ) p k) (snd_pair p k) (.eqRefl i)

theorem cost_at (k N j : PTm n) :
    Γ ⊢[PRAAx] inst2 costRows j (pairT k N) ≐ rowCost k N j := by
  simpa [costRows, inst2, inst3, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using
    congrInst3 (rowCost (var 0) (var 1) (var 2)) (fst_pair (Γ := Γ) k N) (snd_pair k N) (.eqRefl j)

private theorem surrogate_at (p k N j : PTm n) :
    let B := two*N
    let s := ap2 nameF p (scaleParameter k (scaleAt B j))
    let g := ap2 inverseF p (factorParameter k (commonAt B j))
    let u := ap2 inverseF p (factorParameter k (leftAt B j))
    let v := ap2 inverseF p (factorParameter k (rightAt B j))
    Γ ⊢[PRAAx] inst2 (productRows scaleRows reciprocalRows) j (surrogateParam p k N) ≐
      qmul (qmul (qmul s g) u) v := by
  intro B s g u v
  let q := quo j B
  let r := quo q B
  have sRead := scale_at (Γ := Γ) p k (quo r B)
  have gRead := TwistReciprocalEnvelope.row_at (Γ := Γ) p prefixNumerator one (two*k) k (rem r B)
  have uRead := TwistReciprocalEnvelope.row_at (Γ := Γ) p prefixNumerator one (two*k) k (rem q B)
  have vRead := TwistReciprocalEnvelope.row_at (Γ := Γ) p prefixNumerator one (two*k) k (rem j B)
  exact (product_row_at scaleRows reciprocalRows B (pairT p k) (factorData p k) j).eqTrans
    (qmul_congr (qmul_congr (qmul_congr sRead gRead) uRead) vRead)

theorem occupied_error_at (p k N j : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hN : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j (boxSize N))
    (inside : Γ ⊢[PRAAx] lt (backward N j) (pairSize N)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 pairRows (backward N j) (pairParam p k N))
      (inst2 (productRows scaleRows reciprocalRows) j (surrogateParam p k N)) (inst2 costRows j (pairT k N)) (unit p) := by
  let B := two*N
  let s := scaleAt B j
  let g := commonAt B j
  let u := leftAt B j
  let v := rightAt B j
  let q := shifted prefixNumerator (two*k)
  let c := pairNumerator k
  have source_at (a : PTm n) : Γ ⊢[PRAAx] GaussianEulerPositiveScalingConstant.source (two*k) (succ a) one :=
    .andI (Common.one_le_two_mul k hk) (.andI (Common.one_le_succ _) (le_refl one))
  have hS := name_regular c (two*k) s one (source_at _)
  have hG := inverse_regular q (two*k) g one (source_at _)
  have hU := inverse_regular q (two*k) u one (source_at _)
  have hV := inverse_regular q (two*k) v one (source_at _)
  have w := occupied_prefix_weight k N j hk hN hj inside
  have h := sample_error_of_cross pairF nameF inverseF inverseF inverseF
    (pairData c (two*k) (leftIndex N (backward N j)) (rightIndex N (backward N j)))
    (scaleParameter k s) (factorParameter k g) (factorParameter k u) (factorParameter k v) p hS hG hU hV w
  exact distance_congr (pair_at p k N (backward N j)).eqSymm (surrogate_at p k N j).eqSymm
    (cost_at k N j).eqSymm (.eqRefl _) h

/-- The exact per-entry radius has a single PR maximum over the factor box. -/
theorem uniform_error (p k N : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] occupiedDistance pairRows (pairBody (productRows scaleRows reciprocalRows)) N
      (pairParam p k N) (pairT N (surrogateParam p k N)) (finiteMaximum costRows (boxSize N) (pairT k N)) (unit p) := by
  refine uniform_surrogate_distance _ _ _ N _ _ _ _ hN (unit_positive p) ?_
  ipra_enter [hj, inside] with [hk, hN]
    using [subst_pairParam, subst_surrogateParam, GaussianCoefficientNameBounds.subst_unit, TwistSquarePairBox.subst_boxSize]
  exact occupied_error_at (Syn.shift p) (Syn.shift k) (Syn.shift N) (var 0) hk hN hj inside

#print axioms uniform_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareBoxSampleError
