import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistCoefficient

/-!
# The paired character columns right of one through the logarithmic derivatives

`PrimeRemainderComplexFiniteEuler` exchanges the finite signed sum
`Σ_{t ≤ X} w(t)·signedColumn q d c t` (the character column of level `q` minus the column of the
twisted characters `ψ·χ_d` at level `q·d`) into `count q + 1` paired columns:

* for an ordinal `j < count q` the column is `eulerHead q j − eulerHead (q·d) (e_j)`, where
  `e_j = entry (table q d) j` is the ordinal of `χ_j·χ_d` at level `q·d`
  (`PrimeRemainderTwistOrdinal.table`);
* the last column is `eulerPrefix q − eulerHead (q·d) (e_{count q})`, the principal prefix of level
  `q` paired with the twist of the principal character.

For an odd prime `d` coprime to `q` every `e_j` is a live (nonprincipal) ordinal of level `q·d`
(`PrimeRemainderTwistValidity.twist_table_live`), so `StageOneOverlapClassSum.
euler_head_against_log_derivative` applies at both levels on the common schedule of the heads
(`headPrecision r b`, `headClock …`, `headCutoff r b`), at the points right of one

  `s = a/b + i·(j − b·H)/b`,   `b < a ≤ 3b`,   `j ≤ 2bH`,   `H ≤ J + 8`.

* `model_at`: `modelBody` at the ordinal `o` reads `−P_o'/P_o(s) − (−P_{e_o}'/P_{e_o}(s))`, the
  Taylor logarithmic derivatives (`PrimeWindowTowerCharactersSum.logDerivative`) of the character
  `o` of level `q` and of its twist at level `q·d`.
* `signed_against_model`: the paired columns are within `(6·count q + 3)/2^r` of

      twistedModel = Σ_{o < count q} (−P_o'/P_o − (−P_{e_o}'/P_{e_o}))
                       + (principal prefix − (−P_{e_C}'/P_{e_C})),     C = count q,

  for every stage `k` above `taylorStage r q J b` and `taylorStage r (q·d) J b`.

Not proved here: the principal prefix is not compared with an analytic object (see
`MellinTwistPrincipal`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistColumns

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column columnSumBody columnFirst column_sum_at)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalMetric (distanceBounded qsub subst_qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalSyntheticDivision (qadd_congr)
open GeneratedExponentTables (count)
open PrimeRemainderComplexFiniteEuler (weightBody weightData)
open PrimeRemainderDirectTwistedFubini (matrix parameters)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open PrimeWindowTowerCharactersSum (logDerivative subst_logDerivative)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterFractionalLogName (characterClock)
open RetainedVaryingEulerProduct (eulerHead)
open StageOneOverlapClassSum (headCutoff headPrecision headClock euler_head_against_log_derivative)
open StageOneOverlapLogDerivative (taylorStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The model body -/

/-- The packed data `(q, d, J, k, z)` of the model body. -/
def modelData (q d J k z : PTm n) : PTm n := pairT (pairT q d) (pairT J (pairT k z))

/-- At the ordinal `o`: the logarithmic derivative of the character `o` of level `q` minus that of
its twist `e_o` at level `q·d`. -/
def modelBody : PTm 2 :=
  let y := var 1
  let q := fstT (fstT y)
  let d := sndT (fstT y)
  let J := fstT (sndT y)
  let k := fstT (sndT (sndT y))
  let z := sndT (sndT (sndT y))
  qsub (logDerivative q (var 0) J k z) (logDerivative (q*d) (entry (table q d) (var 0)) J k z)

theorem model_at (o q d J k z : PTm n) :
    Γ ⊢[PRAAx] inst2 modelBody o (modelData q d J k z) ≐
      qsub (logDerivative q o J k z) (logDerivative (q*d) (entry (table q d) o) J k z) := by
  let y := modelData q d J k z
  have e1 : Γ ⊢[PRAAx] fstT y ≐ pairT q d := fst_pair _ _
  have e2 : Γ ⊢[PRAAx] sndT y ≐ pairT J (pairT k z) := snd_pair _ _
  have eq : Γ ⊢[PRAAx] fstT (fstT y) ≐ q := (congrFst e1).eqTrans (fst_pair _ _)
  have ed : Γ ⊢[PRAAx] sndT (fstT y) ≐ d := (congrSnd e1).eqTrans (snd_pair _ _)
  have eJ : Γ ⊢[PRAAx] fstT (sndT y) ≐ J := (congrFst e2).eqTrans (fst_pair _ _)
  have e3 : Γ ⊢[PRAAx] sndT (sndT y) ≐ pairT k z := (congrSnd e2).eqTrans (snd_pair _ _)
  have ek : Γ ⊢[PRAAx] fstT (sndT (sndT y)) ≐ k := (congrFst e3).eqTrans (fst_pair _ _)
  have ez : Γ ⊢[PRAAx] sndT (sndT (sndT y)) ≐ z := (congrSnd e3).eqTrans (snd_pair _ _)
  have read : Γ ⊢[PRAAx]
      qsub (logDerivative (fstT (fstT y)) o (fstT (sndT y)) (fstT (sndT (sndT y))) (sndT (sndT (sndT y))))
        (logDerivative (fstT (fstT y)*sndT (fstT y)) (entry (table (fstT (fstT y)) (sndT (fstT y))) o)
          (fstT (sndT y)) (fstT (sndT (sndT y))) (sndT (sndT (sndT y)))) ≐
      qsub (logDerivative q o J k z) (logDerivative (q*d) (entry (table q d) o) J k z) := by
    ipra_congr (qsub (logDerivative (var 0) (var 5) (var 2) (var 3) (var 4))
        (logDerivative (var 0*var 1) (entry (table (var 0) (var 1)) (var 5)) (var 2) (var 3) (var 4)) : PTm 6)
      with [eq,ed,eJ,ek,ez,.eqRefl o]
      using [subst_qsub,subst_logDerivative,subst_entry,PrimeRemainderRealMeanRows.subst_table,PTm.subst_mul]
  simpa only [modelBody,inst2,subst_qsub,subst_logDerivative,subst_entry,PrimeRemainderRealMeanRows.subst_table,
    PTm.subst_mul,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons] using read

/-- The model of the paired columns: the paired nonprincipal logarithmic derivatives plus the
principal value `P` paired with the twist of the principal character. -/
def twistedModel (q d J k z P : PTm n) : PTm n :=
  qadd (sum modelBody (count q) (modelData q d J k z))
    (qsub P (logDerivative (q*d) (entry (table q d) (count q)) J k z))

/-! ### The comparison -/

/-- **The paired columns right of one.** -/
theorem signed_against_model (r q d J k a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (hk' : Γ ⊢[PRAAx] le (taylorStage r (q*d) J b) k) :
    let p := headPrecision r b
    let K := headClock r a b j (b*H) b
    let X := headCutoff r b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (columnFirst (matrix weightBody) X (succ (count q)) (parameters q d (characterClock p) (weightData p K p a b j (b*H) b)))
      (twistedModel q d J k z (eulerPrefix q p K p a b j (b*H) b X zero))
      (count q*(num 3+num 3)+(zero+num 3)) (unit r) := by
  intro p K X z
  let c := characterClock p
  let P := parameters q d c (weightData p K p a b j (b*H) b)
  let M := matrix weightBody
  let f := columnSumBody M
  let y := modelData q d J k z
  let E := eulerPrefix q p K p a b j (b*H) b X zero
  let C0 := count q
  have hU : Γ ⊢[PRAAx] le one (unit r) := unit_positive r
  have hqd : Γ ⊢[PRAAx] le one (q*d) :=
    positive_product _ _ hq (le_trans Common.one_le_two (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))
  -- the nonprincipal columns
  have heads : Γ ⊢[PRAAx] distanceBounded (sum f C0 (pairT X P)) (sum modelBody C0 y) (C0*(num 3+num 3)) (unit r) := by
    refine sum_distance_of_counterexample f modelBody C0 (pairT X P) y (num 3+num 3) (unit r) hU ?_
    let w := counterexample f modelBody C0 (pairT X P) y (num 3+num 3) (unit r)
    let Δ := lt w C0 :: Γ
    have hw : Δ ⊢[PRAAx] lt w C0 := Prf.hyp0
    have hw' : Δ ⊢[PRAAx] lt w (succ (count q)) := le_trans hw (le_succ_self _)
    have live := (twist_table_live q d w hq.wk hd.wk ho.wk hc.wk hw').andE₁
    have own := euler_head_against_log_derivative r q w J k a b H j hq.wk hw hb.wk ha.wk h3.wk hj.wk hH.wk hk.wk
    have twin := euler_head_against_log_derivative r (q*d) (entry (table q d) w) J k a b H j hqd.wk live
      hb.wk ha.wk h3.wk hj.wk hH.wk hk'.wk
    have left : Δ ⊢[PRAAx] inst2 f w (pairT X P) ≐
        qsub (eulerHead q w c p K p a b j (b*H) b X) (eulerHead (q*d) (entry (table q d) w) c p K p a b j (b*H) b X) :=
      (column_sum_at M w X P).eqTrans
        (PrimeRemainderComplexFiniteEuler.retained_column_readback q d c p K p a b j (b*H) b X w hw)
    exact distance_congr left.eqSymm (model_at w q d J k z).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_difference_same _ _ _ _ _ _ _ hU.wk own twin)
  -- the principal column
  have liveC := (twist_table_live q d (count q) hq hd ho hc (le_refl _)).andE₁
  have twinC := euler_head_against_log_derivative r (q*d) (entry (table q d) (count q)) J k a b H j hqd liveC
    hb ha h3 hj hH hk'
  have last : Γ ⊢[PRAAx] distanceBounded (inst2 f C0 (pairT X P))
      (qsub E (logDerivative (q*d) (entry (table q d) (count q)) J k z)) (zero+num 3) (unit r) :=
    distance_congr ((column_sum_at M C0 X P).eqTrans
        (PrimeRemainderComplexFiniteEuler.principal_column_readback q d c p K p a b j (b*H) b X)).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_difference_same _ _ _ _ _ _ _ hU (distance_refl_zero E (unit r) hU) twinC)
  exact distance_congr (GaussianRationalFiniteSum.sum_succ f C0 (pairT X P)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU heads last)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistColumns
