import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalFrequencyEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterAdditiveGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussFrequency

/-! Exact expansion of the original primitive quadratic twist energy as a
sum of native character products times entries of the additive Gram matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussPairEnergy

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalConjugation (point point_congr point_mul subst_point)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr multiplyBody sum_multiply)
open GaussianRationalFrequencyEnergy (energy energyBody energyMatrix energy_by_pairs matrix_at)
open GaussianRationalFubini (column columnFirst)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalOuterProductSum (entry_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open CharacterAdditiveGram (gram)
open CharacterRootObservation (rootSample subst_rootSample)
open TwistThetaGaussFrequency (frequencyBody frequencySum frequency_at)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def payload (q o d c p : PTm n) : PTm n :=
  pairT (pairT q o) (pairT (pairT d c) p)
ipra_subst payload

def energySum (q o d c p : PTm n) : PTm n :=
  energy frequencyBody (q*d) (q*d) (payload q o d c p)

theorem energy_at (q o d c p k : PTm n) :
    Γ ⊢[PRAAx] inst2 (energyBody frequencyBody) k (pairT (q*d) (payload q o d c p)) ≐
      qmul (frequencySum q o d c p k) (point (frequencySum q o d c p k)) :=
  GaussianRationalFrequencyEnergy.energy_at _ _ _ _

def coefficientPair (q o d c a b : PTm n) : PTm n :=
  qmul (nativeTwist q o d c a) (point (nativeTwist q o d c b))
ipra_subst coefficientPair

def coefficientAtPair (x a b : PTm n) : PTm n :=
  let u := sndT x
  let qo := fstT u
  let dc := fstT (sndT u)
  coefficientPair (fstT qo) (sndT qo) (fstT dc) (sndT dc) a b
ipra_subst coefficientAtPair

theorem coefficient_at (q o d c p a b : PTm n) :
    Γ ⊢[PRAAx] coefficientAtPair (pairT (q*d) (payload q o d c p)) a b ≐ coefficientPair q o d c a b := by
  let x := pairT (q*d) (payload q o d c p)
  let u := sndT x
  let qo := fstT u
  let dc := fstT (sndT u)
  have hq : Γ ⊢[PRAAx] fstT qo ≐ q := by ipra_pair_simp using [qo, u, x, payload]
  have ho : Γ ⊢[PRAAx] sndT qo ≐ o := by ipra_pair_simp using [qo, u, x, payload]
  have hd : Γ ⊢[PRAAx] fstT dc ≐ d := by ipra_pair_simp using [dc, u, x, payload]
  have hc : Γ ⊢[PRAAx] sndT dc ≐ c := by ipra_pair_simp using [dc, u, x, payload]
  change Γ ⊢[PRAAx] coefficientPair (fstT qo) (sndT qo) (fstT dc) (sndT dc) a b ≐ _
  ipra_congr (coefficientPair (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hq, ho, hd, hc, .eqRefl a, .eqRefl b]

def pairBody : PTm 2 :=
  let x := var 1
  let h := fstT x
  let p := sndT (sndT (sndT x))
  let a := quo (var 0) h
  let b := rem (var 0) h
  qmul (coefficientAtPair x a b) (gram p h a b)

theorem pair_at (q o d c p t : PTm n) :
    let h := q*d
    let a := quo t h
    let b := rem t h
    Γ ⊢[PRAAx] inst2 pairBody t (pairT h (payload q o d c p)) ≐
      qmul (coefficientPair q o d c a b) (gram p h a b) := by
  intro h a b
  let x := pairT h (payload q o d c p)
  have hh : Γ ⊢[PRAAx] fstT x ≐ h := by ipra_pair_simp using [x]
  have hp : Γ ⊢[PRAAx] sndT (sndT (sndT x)) ≐ p := by ipra_pair_simp using [x, payload]
  have ha := congrAp2 quoF (.eqRefl t) hh
  have hb := congrAp2 remF (.eqRefl t) hh
  change Γ ⊢[PRAAx] inst2 pairBody t x ≐ _
  simp only [pairBody, inst2, gram, subst_sum, CharacterAdditiveGram.subst_data,
    subst_coefficientAtPair, subst_qmul, subst_ap2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  apply qmul_congr
  · refine (?_ : Γ ⊢[PRAAx] _ ≐ coefficientAtPair x a b).eqTrans (coefficient_at q o d c p a b)
    ipra_congr (coefficientAtPair (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl x, ha, hb]
  · exact sum_index_congr _ hh (congrPairT (congrPairT hp hh) (congrPairT ha hb))

private theorem pair_entry (q o d c p k t : PTm n) :
    let h := q*d
    let a := quo t h
    let b := rem t h
    let w := coefficientPair q o d c a b
    Γ ⊢[PRAAx] inst3 (energyMatrix frequencyBody) k t (pairT h (payload q o d c p)) ≐
      qmul w (inst2 CharacterAdditiveGram.body k (CharacterAdditiveGram.data p h a b)) := by
  intro h a b w
  let x := TwistThetaGaussPermutation.data q o d c p k
  let U := nativeTwist q o d c a
  let V := nativeTwist q o d c b
  let A := rootSample p h (rem (a*k) h)
  let B := rootSample p h (rem (b*k) h)
  have phase_swap (r : PTm n) : Γ ⊢[PRAAx]
      rootSample p h (rem (k*r) h) ≐ rootSample p h (rem (r*k) h) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p, .eqRefl h, congrAp2 remF (mul_comm k r) (.eqRefl h)]
  have left := (frequency_at (Γ := Γ) q o d c p k a).eqTrans (qmul_congr (.eqRefl U) (phase_swap a))
  have right := (frequency_at (Γ := Γ) q o d c p k b).eqTrans (qmul_congr (.eqRefl V) (phase_swap b))
  have inner : Γ ⊢[PRAAx]
      inst3 (GaussianRationalOuterProductSum.entry frequencyBody (pointBody frequencyBody)) a b (pairT x x) ≐
        qmul (qmul U A) (point (qmul V B)) := by
    rw [entry_at, point_body_at]
    exact qmul_congr ((congrInst2 _ (.eqRefl a) (fst_pair x x)).eqTrans left)
      (point_congr ((congrInst2 _ (.eqRefl b) (snd_pair x x)).eqTrans right))
  have read := qmul_congr (.eqRefl w) (CharacterAdditiveGram.row_at (Γ := Γ) p h a b k)
  exact (matrix_at frequencyBody h k t (payload q o d c p)).eqTrans
    (inner.eqTrans ((qmul_congr (.eqRefl _) (point_mul V B)).eqTrans
      ((qmul_shuffle U A (point V) (point B)).eqTrans read.eqSymm)))

private theorem pair_column (q o d c p t : PTm n) :
    let h := q*d
    Γ ⊢[PRAAx] column (energyMatrix frequencyBody) t h (pairT h (payload q o d c p)) ≐
      inst2 pairBody t (pairT h (payload q o d c p)) := by
  intro h
  let a := quo t h
  let b := rem t h
  let w := coefficientPair q o d c a b
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody CharacterAdditiveGram.body) h
      (pairT w (CharacterAdditiveGram.data p h a b))).eqTrans
    ((sum_multiply CharacterAdditiveGram.body w h (CharacterAdditiveGram.data p h a b)).eqTrans
      (pair_at q o d c p t).eqSymm)
  ipra_qsum_congr [_live] using [column, h, a, b, w, subst_pairT, subst_payload, Syn.shift,
    PTm.subst_mul, subst_ap2, subst_coefficientPair, CharacterAdditiveGram.subst_data]
  let sh (r : PTm n) := Syn.shift r
  exact pair_entry (sh q) (sh o) (sh d) (sh c) (sh p) (var 0) (sh t)

/-- Sum of squared native Fourier coefficients as a single finite fold
of exact character products against the actual sampled additive Gram matrix. -/
theorem energy_as_gram_sum (q o d c p : PTm n) (hP : Γ ⊢[PRAAx] le one (q*d)) :
    let h := q*d
    Γ ⊢[PRAAx] energySum q o d c p ≐ sum pairBody (h*h) (pairT h (payload q o d c p)) := by
  intro h
  refine (energy_by_pairs frequencyBody h h (payload q o d c p) hP).eqTrans ?_
  ipra_qsum_congr [_live] using [columnFirst, h, Syn.shift, subst_payload, subst_pairT, PTm.subst_mul]
  let sh (r : PTm n) := Syn.shift r
  exact pair_column (sh q) (sh o) (sh d) (sh c) (sh p) (var 0)

#print axioms energy_as_gram_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussPairEnergy
