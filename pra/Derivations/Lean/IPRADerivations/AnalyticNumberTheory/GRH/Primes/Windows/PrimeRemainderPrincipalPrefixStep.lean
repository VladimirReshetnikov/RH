import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealDirichletStep
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUnitArithmetic

/-! The variable real forward difference of the original unregularized
principal prefix agrees with its negative first logarithmic moment. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPrefixStep

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (logSample subst_logSample)
open ComplexQuarticVariation (weight weight_bound)
open CorrectedCharacterScheduledTail (body_at tableData subst_tableData)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint subst_radiusPoint)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (positive_product qmul subst_qmul)
open GaussianRationalMatrixFiniteSums (negativeBody sum_negative)
open GaussianRationalMetric (bounded distanceBounded qnegative subst_qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalReciprocal (bounded_product_one_left)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderRealDirichletStep (fixed_amplitude_step)
open PrimeRemainderRealWeightStep (weightFloor)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalTaylorCommonHead (unitSample unitTable unit_table_at subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)
open RawCharacterRightStripTail (phase_bound power_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev rawBody := CorrectedCharacterWeightedTail.body

def logBody : PTm 2 :=
  qmul (inst2 rawBody (var 0) (sndT (var 1))) (logSample (fstT (var 1)) (succ (var 0)))

def logData (q K p a b u v den : PTm n) : PTm n :=
  pairT p (tableData (unitTable q) q K p a b u v den)

ipra_subst logData [subst_tableData,subst_unitTable,subst_pairT]

def logHead (N q K p a b u v den : PTm n) : PTm n :=
  sum logBody N (logData q K p a b u v den)

private theorem row_at (q K p a b u v den i : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] inst2 rawBody i (tableData (unitTable q) q K p a b u v den) ≐
      unitDirichletRow q K p (succ i) a b u v den :=
  (body_at (unitTable q) q K p a b u v den i).eqTrans
    (qmul_congr (unit_table_at q (succ i) (Common.pos_of_one_le hq)) (.eqRefl _))

theorem log_row_at (q K p a b u v den i : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] inst2 logBody i (logData q K p a b u v den) ≐
      qmul (unitDirichletRow q K p (succ i) a b u v den) (logSample p (succ i)) := by
  let x := tableData (unitTable q) q K p a b u v den
  let l := logData q K p a b u v den
  have f : Γ ⊢[PRAAx] fstT l ≐ p := fst_pair p x
  have s : Γ ⊢[PRAAx] sndT l ≐ x := snd_pair p x
  simp only [logBody,inst2,subst_qmul,subst_reindex2,subst_logSample,subst_sndT,subst_fstT,
    PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have log : Γ ⊢[PRAAx] logSample (fstT l) (succ i) ≐ logSample p (succ i) := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [f,.eqRefl _] using [subst_logSample]
  exact qmul_congr ((congrInst2 rawBody (.eqRefl i) s).eqTrans (row_at q K p a b u v den i hq)) log

theorem principal_row_step (q K p N a b u v den D B : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hK : Γ ⊢[PRAAx] le (weightFloor p b D) K) :
    let U := unit p
    let W := unitDirichletRow q K p N a b u v den
    let V := unitDirichletRow q K p N (a*D+b) (b*D) u v den
    Γ ⊢[PRAAx] distanceBounded (adjacentQuotient W V D) (qnegative (qmul W (logSample p N)))
      (two*(num 17*(N*(D*D))+(B*B)*U+num 14*(D*D))) (N*D*U) := by
  intro U W V
  let t := unitSample q N
  let s := ComplexPhase.sample p N u v den
  let Z := qmul t s
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have tb : Γ ⊢[PRAAx] bounded t one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  have actual := bounded_product_one_left h64 tb (phase_bound p N u v den hN hden hp)
  have hZ : Γ ⊢[PRAAx] bounded Z two one :=
    bounded_radius_mono _ _ _ _ _ h64 (le_refl _)
      (le_of_eq_add (d := num 63) (by ipra_ring)) actual
  have decay := power_weight one K a b N hb (le_congr (one_mul b).eqSymm (.eqRefl _) ha) hN
  have hW : Γ ⊢[PRAAx] bounded (weight K a b N) one N :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) hN
      (le_congr ((congrMul (pw_one N) (.eqRefl _)).eqTrans (mul_comm _ _)) (one_mul _).eqSymm decay)
      (weight_bound K a b N)
  have row (f g : PTm n) : Γ ⊢[PRAAx] unitDirichletRow q K p N f g u v den ≐ qmul Z (weight K f g N) :=
    (qmul_congr (.eqRefl _) (qmul_commutative (weight K f g N) s)).eqTrans
      (qmul_associative t s (weight K f g N)).eqSymm
  exact distance_congr (qmul_congr (.eqRefl _) (qsub_congr (row (a*D+b) (b*D)).eqSymm (row a b).eqSymm))
    (negative_congr (qmul_congr (row a b).eqSymm (.eqRefl _))) (.eqRefl _) (.eqRefl _)
    (fixed_amplitude_step Z two K p N a b D B N hN hb hD hB hBD hK hN hW hZ)

private theorem subst_weight_floor {m : ℕ} (σ : Fin n → PTm m) (p b D : PTm n) :
    Syn.subst σ (weightFloor p b D) = weightFloor (Syn.subst σ p) (Syn.subst σ b) (Syn.subst σ D) := by
  simp [weightFloor,RawCharacterRealWeightAgreement.rawClock,RawCharacterRealWeightAgreement.comparisonBit]

theorem principal_prefix_step (q K p a b u v den D B N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hK : Γ ⊢[PRAAx] le (weightFloor p b D) K) :
    let U := unit p
    Γ ⊢[PRAAx] distanceBounded (adjacentQuotient (rawHead N q K p a b u v den)
      (rawHead N q K p (a*D+b) (b*D) u v den) D)
      (qnegative (logHead N q K p a b u v den))
      (num 34*(D*D)*N+(two*((B*B)*U+num 14*(D*D)))*(one+B)) (D*U) := by
  intro U
  let k := radiusPoint D one
  let L := tableData (unitTable q) q K p (a*D+b) (b*D) u v den
  let R := tableData (unitTable q) q K p a b u v den
  let F := multiplyBody (differenceBody rawBody rawBody)
  let G := negativeBody logBody
  let x := logData q K p a b u v den
  let C := two*((B*B)*U+num 14*(D*D))
  let A := num 34*(D*D)
  let E := D*U
  have hE : Γ ⊢[PRAAx] le one E := positive_product D U hD (unit_positive p)
  have rows : Γ ⊢[PRAAx] PrimeRemainderHarmonicDistance.liveRows F G N (pairT k (pairT L R)) x A C E := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (sh N) := Prf.hyp0
    have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
    have hp' : Δ ⊢[PRAAx] le (num 7) (sh p) := by
      simpa only [sh,Syn.shift,PTm.subst_num] using (Order.shift_le hp).wk
    have hN' : Δ ⊢[PRAAx] le (sh N) (unit (sh B)) := by
      simpa only [sh,Syn.shift,subst_unit] using (Order.shift_le hN).wk
    have hK' : Δ ⊢[PRAAx] le (weightFloor (sh p) (sh b) (sh D)) (sh K) := by
      simpa only [sh,Syn.shift,subst_weight_floor] using (Order.shift_le hK).wk
    let left := tableData (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a*sh D+sh b) (sh b*sh D)
      (sh u) (sh v) (sh den)
    let right := tableData (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    let log := logData (sh q) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    let k' := radiusPoint (sh D) one
    have near := principal_row_step (sh q) (sh K) (sh p) (succ i) (sh a) (sh b) (sh u) (sh v)
      (sh den) (sh D) (sh B) hp' (Common.one_le_succ i) (Order.shift_one_le hb).wk (Order.shift_le ha).wk
      (Order.shift_one_le hden).wk (Order.shift_one_le hD).wk (le_trans hi hN') (Order.shift_le hBD).wk hK'
    have rL := row_at (sh q) (sh K) (sh p) (sh a*sh D+sh b) (sh b*sh D) (sh u) (sh v) (sh den) i hq'
    have rR := row_at (sh q) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i hq'
    have read := (multiply_body_at (differenceBody rawBody rawBody) k' i (pairT left right)).eqTrans
      (qmul_congr (.eqRefl _) ((difference_body_at rawBody rawBody i left right).eqTrans (qsub_congr rL rR)))
    have neg : Δ ⊢[PRAAx] inst2 G i log ≐
        qnegative (qmul (unitDirichletRow (sh q) (sh K) (sh p) (succ i) (sh a) (sh b) (sh u) (sh v) (sh den))
          (logSample (sh p) (succ i))) := by
      simpa only [G,negativeBody,inst2,subst_qnegative] using
        negative_congr (log_row_at (sh q) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i hq')
    have joined := distance_congr read.eqSymm neg.eqSymm
      (by ipra_ring : Δ ⊢[PRAAx] (two*(num 17*(succ i*(sh D*sh D))+(sh B*sh B)*unit (sh p)+num 14*(sh D*sh D)))
        ≐ num 34*(sh D*sh D)*succ i+two*((sh B*sh B)*unit (sh p)+num 14*(sh D*sh D)))
      (by ipra_ring : Δ ⊢[PRAAx] succ i*sh D*unit (sh p) ≐ (sh D*unit (sh p))*succ i) near
    simpa only [Δ,i,sh,Syn.shift,k,L,R,A,C,E,U,left,right,log,k',x,subst_pairT,subst_tableData,subst_unitTable,
      subst_logData,subst_radiusPoint,subst_unit,one,two,PTm.subst_succ,PTm.subst_zero,
      PTm.subst_mul,PTm.subst_add,PTm.subst_num] using joined
  have cmp := PrimeRemainderHarmonicDistance.compare F G N (pairT k (pairT L R)) x A C E B hE hN rows
  have read := (sum_multiply (Γ := Γ) (differenceBody rawBody rawBody) k N (pairT L R)).eqTrans
    (qmul_congr (.eqRefl _) (finite_sum_difference rawBody rawBody N L R))
  exact distance_congr read (sum_negative logBody N x) (.eqRefl _) (.eqRefl _) cmp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPrefixStep
