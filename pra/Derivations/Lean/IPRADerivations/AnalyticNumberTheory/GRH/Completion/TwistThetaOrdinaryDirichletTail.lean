import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimePrefixRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianAbelVariation

/-! A geometric Dirichlet shell with the actual Legendre character and
the original quartic weights, at an arbitrary cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletTail

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticAbel (phaseBody productBody)
open ComplexQuarticShellTail (monotoneDropRows rootData root_at_zero phase_at)
open ComplexQuarticVariation (weightedPhase weighted_phase_bound weight_relative_decay)
open GaussianAbelVariation (prefixRadius weightDifference bandScale bandAllowance bandDen bandDen_positive
  bounded_terminal_scaled_bound weighted_phase_drop_row)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_difference_one)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open TwistThetaPrimePrefixRadius (characterBody character_prefix_bound prime_squarefree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientBody : PTm 2 := inst2 characterBody (var 0) (fstT (var 1))
def weightBody : PTm 2 := inst2 phaseBody (var 0) (sndT (var 1))
def body : PTm 2 := productBody coefficientBody weightBody
def data (d K p a b tpos tneg den : PTm n) : PTm n :=
  pairT d (ComplexQuarticEvaluator.data K p zero a b tpos tneg den)
def weightedPrefix (H d K p a b tpos tneg den : PTm n) : PTm n :=
  sum body H (data d K p a b tpos tneg den)

ipra_subst data [ComplexQuarticEvaluator.subst_data]
ipra_subst weightedPrefix

theorem coefficient_at (d i x : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficientBody i (pairT d x) ≐ inst2 characterBody i d := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT d x] coefficientBody ≐ _
  rw [coefficientBody, subst_inst2, subst_fstT]
  simpa only [Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (congrInst2 characterBody (.eqRefl i) (fst_pair d x))

theorem weight_at (d i K p a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (data d K p a b tpos tneg den) ≐
      weightedPhase K p a b tpos tneg den (succ i) := by
  let x := ComplexQuarticEvaluator.data K p zero a b tpos tneg den
  have e : Γ ⊢[PRAAx] inst2 weightBody i (pairT d x) ≐ inst2 phaseBody i x := by
    change Γ ⊢[PRAAx] Syn.subst ![i,pairT d x] weightBody ≐ _
    rw [weightBody, subst_inst2, subst_sndT]
    simpa only [Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      (congrInst2 phaseBody (.eqRefl i) (snd_pair d x))
  exact e.eqTrans (phase_at i K p zero a b tpos tneg den)

private theorem offset_weight_at (start d i K p a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB weightBody) i (pairT start (data d K p a b tpos tneg den)) ≐
      weightedPhase K p a b tpos tneg den (succ (start+i)) :=
  (GaussianRationalFiniteProduct.offset_at weightBody start i _).eqTrans
    (weight_at d (start+i) K p a b tpos tneg den)

private theorem char_window_eq (start H d x : PTm n) :
    Γ ⊢[PRAAx] sum (offB coefficientBody) H (pairT start (pairT d x)) ≐
      sum (offB characterBody) H (pairT start d) := by
  ipra_qsum_congr using [subst_pairT]
  exact coefficient_at (Syn.shift d) (Syn.shift start+var 0) (Syn.shift x)

private theorem character_window (start H d x : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] bounded (sum (offB coefficientBody) H (pairT start (pairT d x)))
      (two*TwistThetaPrimePrefixRadius.radius d) one := by
  have free := prime_squarefree d hd
  have atEnd := character_prefix_bound (start+H) d hd.andE₁ odd free
  have atStart := character_prefix_bound start d hd.andE₁ odd free
  have read := (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) characterBody start H d)
    (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (sum_canonical _ _ _))
  exact bound_congr (read.eqTrans (char_window_eq start H d x).eqSymm)
    (by ipra_ring) (.eqRefl _) (bounded_difference_one atEnd atStart)

private theorem cutoff_difference (start H x : PTm n) :
    Γ ⊢[PRAAx] qsub (sum body (start+H) x) (sum body start x) ≐
      sum (productBody (offB coefficientBody) (offB weightBody)) H (pairT start x) := by
  have off : offB body = productBody (offB coefficientBody) (offB weightBody) := by
    simp [body, offB, productBody, GaussianRationalAbel.productBody]
  have split := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) body start H x
  rw [off] at split
  exact (qsub_congr split (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (sum_canonical _ _ _))

/-- A shell may start and end within a residue cycle. Its terminal
weight has the same Legendre prefix bound as the variation term. -/
theorem shell_band (start H d K p a b tpos tneg den R u : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hden : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (hStart : Γ ⊢[PRAAx] le (unit (two*u)) start) :
    let Y := unit (two*u)
    let cap := two*TwistThetaPrimePrefixRadius.radius d
    let w := rootWeight K a b (succ start)
    Γ ⊢[PRAAx] bounded
      (qsub (weightedPrefix (start+H) d K p a b tpos tneg den) (weightedPrefix start d K p a b tpos tneg den))
      (two*cap*bandScale p Y u*w+H*(cap*bandAllowance K p R Y)) (bandDen K p Y u) := by
  intro Y cap w
  let G := ComplexQuarticEvaluator.data K p zero a b tpos tneg den
  let x := pairT start (pairT d G)
  let y := rootData start K a b
  let X := bandDen K p Y u
  have hX := bandDen_positive (Γ := Γ) K p Y u (unit_positive (two*u))
  have hPref : Γ ⊢[PRAAx] prefixRadius (offB coefficientBody) H x cap one := by
    have hp := LeanProofs.IPRA.AnalyticNumberTheory.Fermat.prime_shift hd
    ipra_enter [_hi] with [odd] using [prefixRadius, x, G, cap, TwistThetaPrimePrefixRadius.radius,
      TwistCharacterPowerBound.dyadicExponent, isqrt, ComplexQuarticEvaluator.subst_data]
    ipra_scope i sh Δ
    exact character_window (sh start) (succ i) (sh d)
      (ComplexQuarticEvaluator.data (sh K) (sh p) zero (sh a) (sh b) (sh tpos) (sh tneg) (sh den))
      hp.wk odd
  have hDrop : Γ ⊢[PRAAx] monotoneDropRows (weightDifference (offB weightBody)) (offB rwG)
      H x y (bandScale p Y u) (bandAllowance K p R Y) X := by
    ipra_enter [_hi] with [hb, hab, hden, hR, hRs, hStart] using [ComplexQuarticShellTail.subst_monotoneDropRows,
      x, G, y, X, Y, subst_data, ComplexQuarticEvaluator.subst_data, ComplexQuarticShellTail.subst_rootData,
      GaussianAbelVariation.subst_bandScale, GaussianAbelVariation.subst_bandAllowance, GaussianAbelVariation.subst_bandDen,
      GaussianCoefficientNameBounds.subst_unit, ComplexPhase.subst_coefficient]
    ipra_scope i sh Δ
    exact weighted_phase_drop_row (offB weightBody) _ (sh start) i (sh K) (sh p) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) (sh R) two (sh u) (unit (two*sh u))
      hb hab hden hR hRs hStart (unit_positive _) hStart
      (offset_weight_at (sh start) (sh d) i (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den))
      (offset_weight_at (sh start) (sh d) (succ i) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den))
  let N := succ (start+H)
  have hW := weighted_phase_bound (Γ := Γ) K p a b tpos tneg den N (.andI (Common.one_le_succ _) hden)
  have hWeight : Γ ⊢[PRAAx] bounded (inst2 (offB weightBody) H x) (bandScale p Y u*w) X := by
    apply bounded_radius_mono _ _ _ _ _ (unit_positive K) hX _
      (bound_congr (offset_weight_at start d H K p a b tpos tneg den).eqSymm (.eqRefl _) (.eqRefl _) hW)
    have dec := rw_anti (Γ := Γ) K a b (Common.succ_le_succ (le_add_right start H))
    exact le_congr (by dsimp only [N, bandDen, bandScale]; ipra_ring)
      (by dsimp only [w, bandScale]; ipra_ring)
      (mul_le_mul_right (bandScale p Y u*unit K) dec)
  have near := bounded_terminal_scaled_bound _ _ _ H x y cap one (bandScale p Y u)
    (bandAllowance K p R Y) X (bandScale p Y u*w) (le_refl one) hX
    (character_window start H d G hd odd) hWeight hPref hDrop
  have top := root_at_zero (Γ := Γ) start K a b
  have hm : Γ ⊢[PRAAx] le
      (monus (inst2 (offB rwG) zero y) (inst2 (offB rwG) H y)) w :=
    le_congr (.eqRefl _) top (Common.monus_le_self _ _)
  have joined := add_le_add₂ (le_refl (cap*(bandScale p Y u*w)))
    (add_le_add₂ (mul_le_mul_left (cap*bandScale p Y u) hm) (le_refl (H*(cap*bandAllowance K p R Y))))
  exact GaussianCoefficientNameBounds.bounded_radius_mono_same hX
    (le_congr (.eqRefl _) (by ipra_ring) joined)
    (bound_congr (cutoff_difference start H (data d K p a b tpos tneg den)).eqSymm (.eqRefl _) (one_mul X) near)

/-- The exact quartic shell pays one inverse dyadic unit with the
Legendre radius, independently of cycle alignment. -/
theorem shell_geometric (start H d K p a b tpos tneg den R u S : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hden : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (hStart : Γ ⊢[PRAAx] le (unit (two*u)) start)
    (hH : Γ ⊢[PRAAx] le H (S*unit (two*u))) (hp : Γ ⊢[PRAAx] le (two*u) p) :
    let cap := two*TwistThetaPrimePrefixRadius.radius d
    Γ ⊢[PRAAx] bounded
      (qsub (weightedPrefix (start+H) d K p a b tpos tneg den) (weightedPrefix start d K p a b tpos tneg den))
      (cap*(num 6+S*(num 3*R+two))) (unit u) := by
  intro cap
  let T := unit u
  let Y := unit (two*u)
  let U := unit K
  let V := unit p
  let w := rootWeight K a b (succ start)
  have hW : Γ ⊢[PRAAx] le (T*w) U :=
    weight_relative_decay K a b _ two u hb hab (le_trans hStart (le_succ_self _))
  have hHV : Γ ⊢[PRAAx] le H (S*V) :=
    le_trans hH (mul_le_mul_left S (GaussianExponentialReference.unit_monotone hp))
  apply bounded_radius_mono _ _ _ _ _ (bandDen_positive K p Y u (unit_positive _)) (unit_positive u) _
    (shell_band start H d K p a b tpos tneg den R u hd odd hb hab hden hR hRs hStart)
  change Γ ⊢[PRAAx] le
    ((two*cap*bandScale p Y u*w+H*(cap*bandAllowance K p R Y))*T)
    ((cap*(num 6+S*(num 3*R+two)))*bandDen K p Y u)
  let scalar (q : PTm n) := Groth.ι (IPRA.Q.mk Γ q)
  ipra_le 6*scalar cap*scalar T*scalar Y*scalar V*sl hW +
    3*scalar cap*scalar U*scalar R*scalar V*scalar T*sl hH +
    2*scalar cap*scalar U*scalar T*scalar Y*sl hHV using
    dsimp only [bandScale, bandAllowance, bandDen, scalar, T, Y, U, V, w]
    ipra_simps
    ring

#print axioms shell_band
#print axioms shell_geometric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletTail
