import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistQuadrature

/-!
# The twisted model as the untwisted model minus the twisted characters

`MellinTwistColumns.twistedModel q d J k z P` groups the logarithmic derivatives by the paired
columns of the twisted Fubini identity. This module regroups it as

  `twisted_model_split`:
  `twistedModel q d J k z P = (Σ_{o < count q} −P_o'/P_o(z) + P) − Σ_{o ≤ count q} −P_{e_o}'/P_{e_o}(z)`,

the untwisted model of `StageOneOverlapClassSum.class_sum_right` (`characterSum q J k z + P`)
minus `twistedCharacterSum q d J k z`, the sum of the Taylor logarithmic derivatives of the
`count q + 1` twisted characters `χ_o·(·|d)` at level `q·d` (`e_o = entry (table q d) o`; the last
one, `o = count q`, is the twist of the principal character). It is an equation between terms.

* `mellin_against_twisted_split`: `MellinTwistQuadrature.mellin_against_twisted_class_sum` with
  this right-hand side:

      (count q + 1)·Q ≈ (1/(s(s−1)))·( Σ_o −P_o'/P_o(s) + principal prefix − Σ_o −P_{e_o}'/P_{e_o}(s) ).

Not proved here: nothing beyond `mellin_against_twisted_class_sum` (same hypotheses).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub subst_qsub distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)
open GaussianRationalMatrixFiniteSums (negativeBody sum_negative)
open GaussianDyadicRowTail (cutoff)
open GeneratedExponentTables (count)
open MellinBridgeClassSum (chainNum chainDen quadratureError)
open MellinBridgePower (mellinPoint atomFactor)
open MellinTwistColumns (modelBody modelData twistedModel)
open MellinTwistQuadrature (twistBridgeError twistTailError twistClassError mellin_against_twisted_class_sum)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (cost)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimePrimitive (ready)
open PrimeRemainderMellinPrimeRows (sourceMass)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeRemainderTwistOrdinal (table)
open PrimeWindowTowerCharactersSum (logDerivative subst_logDerivative characterSum quotientBody quotientData
  quotient_body_at)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterFractionalLogWeight (stride)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headCutoff headPrecision headClock)
open StageOneOverlapLogDerivative (taylorStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst modelData [subst_pairT]

/-- The character `o` of level `q`, read from the model data. -/
def ownBody : PTm 2 :=
  let y := var 1
  logDerivative (fstT (fstT y)) (var 0) (fstT (sndT y)) (fstT (sndT (sndT y))) (sndT (sndT (sndT y)))

/-- The twist `e_o` at level `q·d`, read from the model data. -/
def twistBody : PTm 2 :=
  let y := var 1
  let q := fstT (fstT y)
  let d := sndT (fstT y)
  logDerivative (q*d) (entry (table q d) (var 0)) (fstT (sndT y)) (fstT (sndT (sndT y))) (sndT (sndT (sndT y)))

/-- The sum of the Taylor logarithmic derivatives of the `count q + 1` twisted characters. -/
def twistedCharacterSum (q d J k z : PTm n) : PTm n :=
  sum twistBody (succ (count q)) (modelData q d J k z)

private theorem projections (q d J k z : PTm n) :
    let y := modelData q d J k z
    (Γ ⊢[PRAAx] fstT (fstT y) ≐ q) ∧ (Γ ⊢[PRAAx] sndT (fstT y) ≐ d) ∧ (Γ ⊢[PRAAx] fstT (sndT y) ≐ J) ∧
      (Γ ⊢[PRAAx] fstT (sndT (sndT y)) ≐ k) ∧ (Γ ⊢[PRAAx] sndT (sndT (sndT y)) ≐ z) := by
  intro y
  have e1 : Γ ⊢[PRAAx] fstT y ≐ pairT q d := fst_pair _ _
  have e2 : Γ ⊢[PRAAx] sndT y ≐ pairT J (pairT k z) := snd_pair _ _
  have e3 : Γ ⊢[PRAAx] sndT (sndT y) ≐ pairT k z := (congrSnd e2).eqTrans (snd_pair _ _)
  exact ⟨(congrFst e1).eqTrans (fst_pair _ _),(congrSnd e1).eqTrans (snd_pair _ _),
    (congrFst e2).eqTrans (fst_pair _ _),(congrFst e3).eqTrans (fst_pair _ _),(congrSnd e3).eqTrans (snd_pair _ _)⟩

theorem own_at (o q d J k z : PTm n) :
    Γ ⊢[PRAAx] inst2 ownBody o (modelData q d J k z) ≐ logDerivative q o J k z := by
  obtain ⟨eq,-,eJ,ek,ez⟩ := projections (Γ := Γ) q d J k z
  have read := (show Γ ⊢[PRAAx] _ by
    ipra_congr (logDerivative (var 0) (var 4) (var 1) (var 2) (var 3) : PTm 5)
      with [eq,eJ,ek,ez,.eqRefl o] using [subst_logDerivative])
  simpa only [ownBody,inst2,subst_logDerivative,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using read

theorem twist_at (o q d J k z : PTm n) :
    Γ ⊢[PRAAx] inst2 twistBody o (modelData q d J k z) ≐ logDerivative (q*d) (entry (table q d) o) J k z := by
  obtain ⟨eq,ed,eJ,ek,ez⟩ := projections (Γ := Γ) q d J k z
  have read := (show Γ ⊢[PRAAx] _ by
    ipra_congr (logDerivative (var 0*var 1) (entry (table (var 0) (var 1)) (var 5)) (var 2) (var 3) (var 4) : PTm 6)
      with [eq,ed,eJ,ek,ez,.eqRefl o]
      using [subst_logDerivative,subst_entry,PrimeRemainderRealMeanRows.subst_table,PTm.subst_mul])
  simpa only [twistBody,inst2,subst_logDerivative,subst_entry,PrimeRemainderRealMeanRows.subst_table,PTm.subst_mul,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using read

/-- The untwisted part of the model sum is the character sum of level `q`. -/
theorem own_sum (q d J k z : PTm n) :
    Γ ⊢[PRAAx] sum ownBody (count q) (modelData q d J k z) ≐ characterSum q J k z := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_modelData,PrimeWindowTowerCharactersSum.quotientData,subst_pairT]
  exact (own_at _ _ _ _ _ _).eqTrans (quotient_body_at _ _ _ _ _).eqSymm

private theorem regroup (A P B L : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub A B) (qsub P L) ≐ qsub (qadd A P) (qadd B L) :=
  Prf.eqSymm (GaussianNameArithmetic.sum_difference A B P L)

/-- **Regrouping.** The twisted model is the untwisted model minus the twisted character sum. -/
theorem twisted_model_split (q d J k z P : PTm n) :
    Γ ⊢[PRAAx] twistedModel q d J k z P ≐ qsub (qadd (characterSum q J k z) P) (twistedCharacterSum q d J k z) := by
  let y := modelData q d J k z
  let C0 := count q
  let L := logDerivative (q*d) (entry (table q d) C0) J k z
  let So := sum ownBody C0 y
  let St := sum twistBody C0 y
  have body : modelBody = GaussianRationalFiniteSum.addBody ownBody (negativeBody twistBody) := rfl
  have split : Γ ⊢[PRAAx] sum modelBody C0 y ≐ qsub So St := by
    rw [body]
    exact (GaussianRationalFiniteSum.sum_add ownBody (negativeBody twistBody) C0 y).eqTrans
      (qadd_congr (.eqRefl So) (sum_negative twistBody C0 y))
  have last : Γ ⊢[PRAAx] twistedCharacterSum q d J k z ≐ qadd St L :=
    (GaussianRationalFiniteSum.sum_succ twistBody C0 y).eqTrans (qadd_congr (.eqRefl St) (twist_at C0 q d J k z))
  have step₁ : Γ ⊢[PRAAx] twistedModel q d J k z P ≐ qadd (qsub So St) (qsub P L) :=
    qadd_congr split (.eqRefl (qsub P L))
  have step₂ : Γ ⊢[PRAAx] qadd (qsub So St) (qsub P L) ≐ qsub (qadd So P) (qadd St L) :=
    regroup So P St L
  have step₃ : Γ ⊢[PRAAx] qsub (qadd So P) (qadd St L) ≐
      qsub (qadd (characterSum q J k z) P) (twistedCharacterSum q d J k z) :=
    qsub_congr (qadd_congr (own_sum q d J k z) (.eqRefl P)) last.eqSymm
  exact step₁.eqTrans (step₂.eqTrans step₃)

/-- **The twisted Mellin quadrature, split.** -/
theorem mellin_against_twisted_split (g : Grid) (pM zM BM : PTm 1)
    (r q d J k a b H j s' R E W x t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (hk' : Γ ⊢[PRAAx] le (taylorStage r (q*d) J b) k)
    (htw : Γ ⊢[PRAAx] le (twistPhaseClock d s') (headPrecision r b))
    (hrel : Γ ⊢[PRAAx] le (relativeColumnPrecision q s') (headPrecision r b))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paidE : Γ ⊢[PRAAx] le E (unit (scalarAt pM x)))
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hready : Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(primitiveCost R (scalarAt BM x) (pw E W)+cost (scalarAt BM x) (pw E W)))
      (nodeDen g x))
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ headPrecision r b)
    (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b j (b*H) b)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b)
    (hWb : Γ ⊢[PRAAx] le b W)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ d)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (headPrecision r b))
    (horizon : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (headPrecision r b)*pw E W)
      (scalarAt g.source.horizon x))
    (hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x))
    (hTt : Γ ⊢[PRAAx] le (cutoff (stride one b) t) (pw E W))
    (hXt : Γ ⊢[PRAAx] le (cutoff (stride one b) t) (headCutoff r b)) :
    let p := headPrecision r b
    let K := headClock r a b j (b*H) b
    let X := headCutoff r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterSum q J k z) (eulerPrefix q p K p a b j (b*H) b X zero))
        (twistedCharacterSum q d J k z)))
      (chainNum (quadratureError g BM q x) (sourceMass g.source x*E)
        (twistBridgeError q a b j H (pw E W)) (unit p)
        (twistTailError q b) (unit t)
        (twistClassError q b X r s') (unit s'*unit r))
      (chainDen (sourceMass g.source x*E) (unit p) (unit t) (unit s'*unit r)) := by
  intro p K X I z
  exact distance_congr (.eqRefl _) (qmul_congr (.eqRefl I) (twisted_model_split q d J k z _)) (.eqRefl _) (.eqRefl _)
    (mellin_against_twisted_class_sum g pM zM BM r q d J k a b H j s' R E W x t hq hd ho hc hb ha h3 hj hH hk hk'
      htw hrel hE hW hR paidE zeroOffset hready cover gridPaid hP hZ hB hWb twist modulus mesh horizon hT hTt hXt)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistModel
