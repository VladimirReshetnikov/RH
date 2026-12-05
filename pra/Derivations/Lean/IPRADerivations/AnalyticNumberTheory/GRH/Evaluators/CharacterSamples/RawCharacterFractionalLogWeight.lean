import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterDyadicRate
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail

/-! Logarithm-weighted rows and dyadic blocks at a varying rational real part. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogWeight

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (primeSample subst_primeSample)
open GeneratedExponentTables (count subst_count)
open ComplexPhase (logSample subst_logSample)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_den)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (power subst_power bounded_product_one_left bound_congr)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalPowerAlgebra (power_one qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiniteProduct (offset_at)
open GaussianScalarExponentialProductTail (sum_bound termsBounded)
open NonprincipalHarmonicLogDyadicBound (log_sample_bounded)
open ChangedLevelPrimePrefix (prefixData subst_prefixData source_row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A budget of this many dyadic index scales pays both the requested
power of the sampled logarithm and one further factor two. -/
def stride (k b : PTm n) : PTm n := succ k*b

ipra_subst stride [PTm.subst_succ,PTm.subst_mul]

private theorem log_power_budget (B s r k : PTm n) (hB : Γ ⊢[PRAAx] le B (s*succ r)) :
    Γ ⊢[PRAAx] le (pw B k) (pw s k*unit (r*k)) := by
  have step := pw_le_pw k (RationalClosure.succ_le_two_pow (Γ := Γ) r)
  exact le_trans (pw_le_pw k hB)
    (le_congr (pw_mul_bases s (succ r) k).eqSymm
      (congrMul (.eqRefl _) (pw_pow two r k)) (mul_le_mul_left (pw s k) step))

/-- Multiply an original sampled character row by an arbitrary factor
whose dyadic radius grows like a kth power of the index logarithm.
The index stride uses the certified gap rather than the rational denominator. -/
theorem weighted_factor_bound_at_gap (z q ordinal c K p N a b d u v den B k r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (hgap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap d a b) (hd : Γ ⊢[PRAAx] le one den)
    (hN : Γ ⊢[PRAAx] le (unit (r*stride k d)) N)
    (hB : Γ ⊢[PRAAx] le B (stride k d*succ r))
    (hz : Γ ⊢[PRAAx] bounded z (pw B k) one) :
    Γ ⊢[PRAAx] bounded (qmul z (primeSample q ordinal c K p N a b u v den))
      (pw (stride k d) k*num 17) (num 16*(N*unit r)) := by
  let J := r*succ k
  let C := pw (stride k d) k
  have height : Γ ⊢[PRAAx] le (unit (J*d)) N :=
    le_congr (congrAp2 powF (by unfold J stride; ipra_ring) (.eqRefl _)) (.eqRefl _) hN
  have hn := le_trans (unit_positive (J*d)) height
  have row := RawCharacterRightStripTail.factor_of_weight (N*unit J) q ordinal c K p N a b u v den
    (Common.pos_of_one_le hq) ho hc hp hn (positive_product _ _ hn (unit_positive J))
    (RawCharacterDyadicRate.weight J d K a b N hb hgap height) hd
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have denPos (i : PTm n) : Γ ⊢[PRAAx] le one (num 16*(N*unit i)) :=
    positive_product _ _ h16 (positive_product _ _ hn (unit_positive i))
  have small := bounded_product_one_left (denPos J) hz row
  have exp : Γ ⊢[PRAAx] unit (r*k)*unit r ≐ unit J :=
    (pw_add two (r*k) r).eqSymm.eqTrans (congrAp2 powF (by unfold J; ipra_ring) (.eqRefl _))
  have cross : Γ ⊢[PRAAx] le ((pw B k*num 17)*(num 16*(N*unit r)))
      ((C*num 17)*(num 16*(N*unit J))) := by
    have pay := mul_le_mul_right (num 17*(num 16*N)*unit r) (log_power_budget B (stride k d) r k hB)
    exact le_congr (by ipra_ring)
      ((show Γ ⊢[PRAAx] (C*unit (r*k))*(num 17*(num 16*N)*unit r) ≐
          (C*num 17)*(num 16*N)*(unit (r*k)*unit r) by ipra_ring).eqTrans
        ((congrMul (.eqRefl _) exp).eqTrans (by ipra_ring))) pay
  exact bounded_radius_mono _ _ _ _ _ (denPos J) (denPos r) cross small

/-- Multiply an original sampled character row by an arbitrary factor
whose dyadic radius grows like a kth power of the index logarithm. -/
private theorem denominator_gap (a b : PTm n) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
  .andI (le_trans (le_succ_self b) ha)
    (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))

theorem weighted_factor_bound (z q ordinal c K p N a b u v den B k r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den)
    (hN : Γ ⊢[PRAAx] le (unit (r*stride k b)) N)
    (hB : Γ ⊢[PRAAx] le B (stride k b*succ r))
    (hz : Γ ⊢[PRAAx] bounded z (pw B k) one) :
    Γ ⊢[PRAAx] bounded (qmul z (primeSample q ordinal c K p N a b u v den))
      (pw (stride k b) k*num 17) (num 16*(N*unit r)) := by
  exact weighted_factor_bound_at_gap z q ordinal c K p N a b b u v den B k r
    hq ho hc hp hb (denominator_gap a b ha) hd hN hB hz

/-- The actual sampled coefficient for the positive logarithmic
weight of order k. -/
def term (q ordinal c K p l N a b u v den k : PTm n) : PTm n :=
  qmul (power (logSample l N) k) (primeSample q ordinal c K p N a b u v den)

ipra_subst term [GaussianRationalHorner.subst_qmul,subst_power,subst_logSample,subst_primeSample]

theorem first_term (q ordinal c K p l N a b u v den : PTm n) :
    Γ ⊢[PRAAx] term q ordinal c K p l N a b u v den one ≐
      qmul (primeSample q ordinal c K p N a b u v den) (logSample l N) :=
  (qmul_congr (power_one _ (RationalGaussianEmbedding.embed_canonical _)) (.eqRefl _)).eqTrans
    (qmul_commutative _ _)

theorem term_bound_at_gap (q ordinal c K p l N a b g u v den B k r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (hgap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap g a b) (hd : Γ ⊢[PRAAx] le one den)
    (hN : Γ ⊢[PRAAx] le (unit (r*stride k g)) N)
    (hNB : Γ ⊢[PRAAx] le N (unit B))
    (hB : Γ ⊢[PRAAx] le B (stride k g*succ r)) :
    Γ ⊢[PRAAx] bounded (term q ordinal c K p l N a b u v den k)
      (pw (stride k g) k*num 17) (num 16*(N*unit r)) :=
  weighted_factor_bound_at_gap _ q ordinal c K p N a b g u v den B k r hq ho hc hp hb hgap hd hN hB
    (bounded_power_integer _ B k (log_sample_bounded l N B (le_trans (unit_positive _) hN) hNB))

theorem term_bound (q ordinal c K p l N a b u v den B k r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den)
    (hN : Γ ⊢[PRAAx] le (unit (r*stride k b)) N)
    (hNB : Γ ⊢[PRAAx] le N (unit B))
    (hB : Γ ⊢[PRAAx] le B (stride k b*succ r)) :
    Γ ⊢[PRAAx] bounded (term q ordinal c K p l N a b u v den k)
      (pw (stride k b) k*num 17) (num 16*(N*unit r)) :=
  term_bound_at_gap q ordinal c K p l N a b b u v den B k r hq ho hc hp hb (denominator_gap a b ha) hd hN hNB hB

def data (q ordinal c K p l a b u v den k : PTm n) : PTm n :=
  pairT (pairT l k) (prefixData q ordinal c K p a b u v den)

ipra_subst data [subst_pairT,subst_prefixData]

def body : PTm 2 :=
  let i := var 0
  let x := var 1
  qmul (power (logSample (fstT (fstT x)) (succ i)) (sndT (fstT x)))
    (inst2 CorrectedCharacterWeightedTail.body i (sndT x))

theorem body_at (q ordinal c K p l a b u v den k i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] inst2 body i (data q ordinal c K p l a b u v den k) ≐
      term q ordinal c K p l (succ i) a b u v den k := by
  let y := prefixData q ordinal c K p a b u v den
  let x := pairT (pairT l k) y
  have left := fst_pair (Γ := Γ) (pairT l k) y
  have right := snd_pair (Γ := Γ) (pairT l k) y
  have logClock := (congrFst left).eqTrans (fst_pair l k)
  have order := (congrSnd left).eqTrans (snd_pair l k)
  have pow : Γ ⊢[PRAAx] power (logSample (fstT (fstT x)) (succ i)) (sndT (fstT x)) ≐
      power (logSample l (succ i)) k := by
    ipra_congr (power (logSample (var 0) (var 1)) (var 2) : PTm 3)
      with [logClock,.eqRefl _,order]
  simp only [body,inst2,subst_reindex2,GaussianRationalHorner.subst_qmul,subst_power,subst_logSample,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_succ]
  exact GaussianRationalSyntheticDivision.qmul_congr pow
    ((congrInst2 CorrectedCharacterWeightedTail.body (.eqRefl i) right).eqTrans
      (source_row q ordinal c K p a b u v den i (Common.pos_of_one_le hq)))

/-- On any partial dyadic block the original logarithm-weighted sum
retains one factor two of decay per completed stride. -/
theorem block_bound_at_gap (q ordinal c K p l a b g u v den M L B k r P : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (hgap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap g a b) (hd : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (unit (r*stride k g)) M) (hL : Γ ⊢[PRAAx] le L (M*P))
    (hCap : Γ ⊢[PRAAx] le (M+L) (unit B)) (hB : Γ ⊢[PRAAx] le B (stride k g*succ r)) :
    Γ ⊢[PRAAx] bounded (sum (offB body) L (pairT M (data q ordinal c K p l a b u v den k)))
      ((pw (stride k g) k*num 17)*P) (num 16*unit r) := by
  let x := data q ordinal c K p l a b u v den k
  let A := pw (stride k g) k*num 17
  let E := num 16*(M*unit r)
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hn := le_trans (unit_positive _) hM
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ h16 (positive_product _ _ hn (unit_positive r))
  have rows : Γ ⊢[PRAAx] termsBounded (offB body) L (pairT M x) A E := by
    refine .allI (.impI ?_)
    simp only [x,A,E,Syn.shift,subst_pairT,subst_data,subst_stride,subst_unit,
      PTm.subst_mul,PTm.subst_num,subst_ap2]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    let N := succ (sh M+i)
    let y := data (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh l) (sh a) (sh b)
      (sh u) (sh v) (sh den) (sh k)
    have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
    have ho' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
      simpa only [sh,Syn.shift,subst_count] using (Order.shift_lt ho).wk
    have hc' : Δ ⊢[PRAAx] le (num 552) (sh c) := by
      simpa only [sh,Syn.shift,PTm.subst_num] using (Order.shift_le hc).wk
    have hp' : Δ ⊢[PRAAx] le (num 7) (sh p) := by
      simpa only [sh,Syn.shift,PTm.subst_num] using (Order.shift_le hp).wk
    have hM' : Δ ⊢[PRAAx] le (unit (sh r*stride (sh k) (sh g))) (sh M) := by
      simpa only [sh,Syn.shift,subst_unit,subst_stride,PTm.subst_mul] using (Order.shift_le hM).wk
    have hCap' : Δ ⊢[PRAAx] le (sh M+sh L) (unit (sh B)) := by
      simpa only [sh,Syn.shift,subst_unit,PTm.subst_add] using (Order.shift_le hCap).wk
    have hB' : Δ ⊢[PRAAx] le (sh B) (stride (sh k) (sh g)*succ (sh r)) := by
      simpa only [sh,Syn.shift,subst_stride,PTm.subst_mul,PTm.subst_succ] using (Order.shift_le hB).wk
    have lower : Δ ⊢[PRAAx] le (sh M) N := le_trans (le_add_right _ _) (le_succ_self _)
    have top : Δ ⊢[PRAAx] le N (unit (sh B)) := le_trans
      (le_congr (add_succ (sh M) i) (.eqRefl _) (add_le_add_left (sh M) Prf.hyp0)) hCap'
    have gap' : Δ ⊢[PRAAx] RawCharacterDyadicRate.gap (sh g) (sh a) (sh b) := by
      simpa only [sh,Syn.shift,Fm.shift,RawCharacterDyadicRate.subst_gap] using hgap.shift.wk
    have actual := term_bound_at_gap (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh l) N (sh a) (sh b) (sh g)
      (sh u) (sh v) (sh den) (sh B) (sh k) (sh r) hq' ho' hc' hp' (Order.shift_one_le hb).wk
      gap' (Order.shift_one_le hd).wk (le_trans hM' lower) top hB'
    have h16' : Δ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
    have common := bounded_radius_mono_den
      (positive_product _ _ h16' (positive_product _ _ (le_trans (unit_positive _) hM') (unit_positive _)))
      (mul_le_mul_left (num 16) (mul_le_mul_right (unit (sh r)) lower)) actual
    have read := (offset_at (Γ := Δ) body (sh M) i y).eqTrans
      (body_at (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh l) (sh a) (sh b)
        (sh u) (sh v) (sh den) (sh k) (sh M+i) hq')
    simpa only [sh,Δ,i,y,Syn.shift,pw] using
      bound_congr read.eqSymm (.eqRefl _) (.eqRefl (num 16*(sh M*unit (sh r)))) common
  exact bounded_radius_mono _ _ _ _ _ hE (positive_product _ _ h16 (unit_positive r))
    (le_congr (by dsimp only [A]; ipra_ring) (by dsimp only [A,E]; ipra_ring)
      (mul_le_mul_right (A*(num 16*unit r)) hL))
    (sum_bound (offB body) L (pairT M x) A E hE rows)

/-- On any partial dyadic block the original logarithm-weighted sum
retains one factor two of decay per completed stride. -/
theorem block_bound (q ordinal c K p l a b u v den M L B k r P : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (unit (r*stride k b)) M) (hL : Γ ⊢[PRAAx] le L (M*P))
    (hCap : Γ ⊢[PRAAx] le (M+L) (unit B)) (hB : Γ ⊢[PRAAx] le B (stride k b*succ r)) :
    Γ ⊢[PRAAx] bounded (sum (offB body) L (pairT M (data q ordinal c K p l a b u v den k)))
      ((pw (stride k b) k*num 17)*P) (num 16*unit r) :=
  block_bound_at_gap q ordinal c K p l a b b u v den M L B k r P hq ho hc hp hb
    (denominator_gap a b ha) hd hM hL hCap hB

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogWeight
