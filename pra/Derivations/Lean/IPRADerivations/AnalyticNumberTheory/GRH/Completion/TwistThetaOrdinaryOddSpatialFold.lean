import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryCharacterCycle
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockReflection

/-! Summing the odd sampled periodization against the native quadratic
character gives twice the original positive first-moment prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSpatialFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFourierOddPeriodization (firstWeight subst_firstWeight paired subst_paired pairedBody paired_at period rowData subst_rowData)
open GaussianRationalBlockReflection (reflectedBody reflected_at reflected_blocks)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply sum_shift_first)
open GaussianRationalFlatMatrixSum (flatSum flatBody flat_body_at flat_eq_row_first)
open GaussianRationalFubini (column columnSumBody column_sum_at columnFirst)
open GaussianRationalHorner (qadd qmul qzero subst_qmul qmul_canonical)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qsub_congr)
open QSumTactics (qsum_compile_add qsum_read_add)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaOrdinaryCharacterCycle (prime_character_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedLine (one_of_gcd_zero)
open TwistThetaOrdinaryGaussCorrelation (prime_character_mod)
open TwistThetaOrdinaryOddReflection (prime_reflected_cell period_rescale)
open TwistThetaSignedPeriodizedRows (reflectedIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def matrixRow (q c d P k r : PTm n) : PTm n := qmul (primeCharacter P r) (paired q c d P k r)
ipra_subst matrixRow

def matrix : PTm 3 :=
  let x := var 2
  let a := fstT x
  let b := sndT x
  matrixRow (fstT a) (sndT a) (fstT b) (sndT b) (var 0) (var 1)

def params (q c d P : PTm n) : PTm n := pairT (pairT q c) (pairT d P)
ipra_subst params

theorem matrix_at (q c d P k r : PTm n) : Γ ⊢[PRAAx]
    inst3 matrix k r (params q c d P) ≐ matrixRow q c d P k r := by
  let x := params q c d P
  change Γ ⊢[PRAAx] inst3 matrix k r x ≐ _
  simp only [matrix, inst3, subst_matrixRow, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hq : Γ ⊢[PRAAx] fstT (fstT x) ≐ q := by ipra_pair_simp using [x, params]
  have hc : Γ ⊢[PRAAx] sndT (fstT x) ≐ c := by ipra_pair_simp using [x, params]
  have hd : Γ ⊢[PRAAx] fstT (sndT x) ≐ d := by ipra_pair_simp using [x, params]
  have hP : Γ ⊢[PRAAx] sndT (sndT x) ≐ P := by ipra_pair_simp using [x, params]
  ipra_congr (matrixRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hq, hc, hd, hP, .eqRefl k, .eqRefl r] using [subst_matrixRow]

private theorem column_period (q c d P K r : PTm n) : Γ ⊢[PRAAx]
    column matrix r K (params q c d P) ≐ qmul (primeCharacter P r) (period q c d P K r) := by
  let x := params q c d P
  let z := pairT (primeCharacter P r) (rowData q c d P r)
  refine (?_ : Γ ⊢[PRAAx] column matrix r K x ≐ sum (multiplyBody pairedBody) K z).eqTrans
    (sum_multiply pairedBody _ K _)
  unfold column
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [x, z, Syn.shift, subst_pairT, subst_primeCharacter, subst_rowData, subst_params]
  let sh (u : PTm n) := Syn.shift u
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh K) :: Γ.map Fm.shift
  let v := params (sh q) (sh c) (sh d) (sh P)
  have lhs := (congrInst3 (Γ := Δ) matrix (.eqRefl k) (fst_pair (sh r) v) (snd_pair (sh r) v)).eqTrans
    (matrix_at (sh q) (sh c) (sh d) (sh P) k (sh r))
  have rhs := (multiply_body_at (Γ := Δ) pairedBody (primeCharacter (sh P) (sh r)) k
    (rowData (sh q) (sh c) (sh d) (sh P) (sh r))).eqTrans
    (qmul_congr (.eqRefl _) (paired_at (sh q) (sh c) (sh d) (sh P) k (sh r)))
  exact lhs.eqTrans rhs.eqSymm

def residueSum (q c d P K : PTm n) : PTm n := columnFirst matrix K P (params q c d P)
ipra_subst residueSum [columnFirst, subst_params]

theorem residue_row (q c d P K r : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnSumBody matrix) r (pairT K (params q c d P)) ≐
      qmul (primeCharacter P r) (period q c d P K r) :=
  (column_sum_at matrix r K (params q c d P)).eqTrans (column_period q c d P K r)

def weightedEntry (q c d P t : PTm n) : PTm n := qmul (primeCharacter P t) (firstWeight q t P c d)
ipra_subst weightedEntry

def weightedBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  weightedEntry (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

theorem weighted_at (q c d P t : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedBody t (params q c d P) ≐ weightedEntry q c d P t := by
  let x := params q c d P
  change Γ ⊢[PRAAx] Syn.subst ![t,x] weightedBody ≐ _
  simp only [weightedBody, subst_weightedEntry, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hq : Γ ⊢[PRAAx] fstT (fstT x) ≐ q := by ipra_pair_simp using [x, params]
  have hc : Γ ⊢[PRAAx] sndT (fstT x) ≐ c := by ipra_pair_simp using [x, params]
  have hd : Γ ⊢[PRAAx] fstT (sndT x) ≐ d := by ipra_pair_simp using [x, params]
  have hP : Γ ⊢[PRAAx] sndT (sndT x) ≐ P := by ipra_pair_simp using [x, params]
  ipra_congr (weightedEntry (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hq, hc, hd, hP, .eqRefl t] using [subst_weightedEntry]

def positivePrefix (q c d P N : PTm n) : PTm n := sum weightedBody N (params q c d P)
ipra_subst positivePrefix

private theorem flat_row (q c d P t : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] inst2 (flatBody matrix) t (pairT P (params q c d P)) ≐
      qadd (weightedEntry q c d P t) (weightedEntry q c d P (reflectedIndex P t)) := by
  let k := quo t P
  let r := rem t P
  let b := reflectedIndex P t
  let C := primeCharacter P r
  let U := firstWeight q (k*P+r) P c d
  let V := firstWeight q b P c d
  have pos := Common.pos_of_two_le hp.andE₁
  have hP := Common.one_le_of_pos pos
  have split := (div_mod_at (x := t) pos).andE₁
  have read : Γ ⊢[PRAAx] U ≐ firstWeight q t P c d := by
    have e : Γ ⊢[PRAAx] k*P+r ≐ t := by unfold k r; ipra_lc -natEq split
    ipra_congr (firstWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, e, .eqRefl P, .eqRefl c, .eqRefl d] using [U, subst_firstWeight]
  have neg : Γ ⊢[PRAAx] qmul (primeCharacter P b) V ≐ qnegative (qmul C V) := by
    let eq := prime_reflected_cell P t hp odd class7
    exact (qmul_congr (eq.eqTrans (negative_as_minusOne C)) (.eqRefl V)).eqTrans
      ((GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans (negative_as_minusOne _).eqSymm)
  have separate : Γ ⊢[PRAAx] qmul C (qsub U V) ≐
      qadd (qmul C U) (qnegative (qmul C V)) :=
    (GaussianRationalRoundedPower.multiplication_difference C U V).eqSymm
  exact (flat_body_at matrix P t (params q c d P)).eqTrans ((matrix_at q c d P k r).eqTrans
    (separate.eqTrans (qadd_congr (qmul_congr (prime_character_mod P t hP) read) neg.eqSymm)))

private theorem multiple_zero (q c d P K : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) :
    Γ ⊢[PRAAx] weightedEntry q c d P (P*K) ≐ qzero := by
  have pos := Common.pos_of_two_le hp.andE₁
  have hP := Common.one_le_of_pos pos
  have remZero := TwistThetaClassReflection.remainder_multiple P K pos
  have e : Γ ⊢[PRAAx] primeCharacter P (P*K) ≐ primeCharacter P zero := by
    refine (prime_character_mod P (P*K) hP).eqSymm.eqTrans ?_
    ipra_congr (primeCharacter (var 0) (var 1) : PTm 2) with [.eqRefl P, remZero] using [subst_primeCharacter]
  have nonunit : Γ ⊢[PRAAx] neg (gcd zero P ≐ one) := by
    refine Prf.impI ?_
    ipra_branch h with [hp]
    exact (Common.ne_of_lt hp.andE₁).impE (one_of_gcd_zero h).eqSymm
  exact (qmul_congr (e.eqTrans (prime_character_zero P zero hp nonunit)) (.eqRefl _)).eqTrans (qmul_zero_left _)

/-- Either positive lattice convention gives the same prefix at a conductor multiple. -/
theorem shifted_prefix (q c d P K : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) :
    Γ ⊢[PRAAx] sum (shiftBody weightedBody) (P*K) (params q c d P) ≐ positivePrefix q c d P (P*K) := by
  let x := params q c d P
  let N := P*K
  have tail := (weighted_at (Γ := Γ) q c d P N).eqTrans (multiple_zero q c d P K hp)
  have head := (weighted_at (Γ := Γ) q c d P zero).eqTrans
    ((by ipra_congr (weightedEntry (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, .eqRefl c, .eqRefl d, .eqRefl P, (mul_zero P).eqSymm] using [subst_weightedEntry] :
        Γ ⊢[PRAAx] weightedEntry q c d P zero ≐ weightedEntry q c d P (P*zero)).eqTrans
      (multiple_zero q c d P zero hp))
  have shift := (sum_shift_first (Γ := Γ) weightedBody N x).eqSymm.eqTrans (GaussianRationalFiniteSum.sum_succ weightedBody N x)
  change Γ ⊢[PRAAx] sum (shiftBody weightedBody) N x ≐ sum weightedBody N x
  ipra_gauss_eq with [shift, tail, head, GaussianRationalFiniteSum.sum_canonical (Γ := Γ) (shiftBody weightedBody) N x,
    GaussianRationalFiniteSum.sum_canonical (Γ := Γ) weightedBody N x]

/-- Both signed half-lattices contribute the identical positive
weighted prefix, including the exact zero at its conductor endpoint. -/
theorem residue_sum_as_positive_pair (q c d P K : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7) :
    let T := positivePrefix q c d P (P*K)
    Γ ⊢[PRAAx] residueSum q c d P K ≐ qadd T T := by
  intro T
  let z := params q c d P
  let F := flatBody matrix
  let f := weightedBody
  let g := reflectedBody f
  have hP := Common.one_le_of_pos (Common.pos_of_two_le hp.andE₁)
  have flat : Γ ⊢[PRAAx] residueSum q c d P K ≐ sum F (P*K) (pairT P z) :=
    (GaussianRationalFubini.fubini matrix K P z).eqSymm.eqTrans (flat_eq_row_first matrix K P z hP).eqSymm
  have read : Γ ⊢[PRAAx] sum F (P*K) (pairT P z) ≐
      qadd T (sum g (P*K) (pairT P z)) := by
    refine (?_ : Γ ⊢[PRAAx] sum F (P*K) (pairT P z) ≐ _).eqTrans
      (qsum_compile_add (Γ := Γ) f g (P*K) z (pairT P z) (.eqRefl T) (.eqRefl _)).eqSymm
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_live] with [hp, odd, class7] using [Syn.shift, z, subst_params, subst_pairT, PTm.subst_mul,
      LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, par, subst_ap2]
    ipra_scope t sh Δ
    let y := params (sh q) (sh c) (sh d) (sh P)
    have back := (reflected_at (Γ := Δ) f (sh P) t y).eqTrans
      (weighted_at (sh q) (sh c) (sh d) (sh P) (reflectedIndex (sh P) t))
    have rhs := qsum_read_add f g t y (pairT (sh P) y)
      (weighted_at (sh q) (sh c) (sh d) (sh P) t) back
    exact (flat_row (sh q) (sh c) (sh d) (sh P) t hp odd class7).eqTrans rhs.eqSymm
  exact flat.eqTrans (read.eqTrans (qadd_congr (.eqRefl T)
    ((reflected_blocks f P K z hP).eqTrans (shifted_prefix q c d P K hp))))

def embeddedTerm (q c d P F K r : PTm n) : PTm n :=
  qmul (primeCharacter P r) (period q c d (P*F) K (r*F))
ipra_subst embeddedTerm [GaussianFourierOddPeriodization.subst_period]

def embeddedData (q c d P F K : PTm n) : PTm n := pairVector 5 ![q,c,d,P,F,K]
ipra_subst embeddedData [pairVector, subst_pairT]

private def embeddedTermTemplate : PTm 7 :=
  embeddedTerm (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 0)

def embeddedBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1))) embeddedTermTemplate

theorem embedded_at (q c d P F K r : PTm n) :
    Γ ⊢[PRAAx] inst2 embeddedBody r (embeddedData q c d P F K) ≐ embeddedTerm q c d P F K r := by
  simpa [inst2, embeddedBody, embeddedData, embeddedTermTemplate] using
    subst_pairVector_eq (Γ := Γ) embeddedTermTemplate r ![q,c,d,P,F,K]

def conductorSum (q c d P F K : PTm n) : PTm n := sum embeddedBody P (embeddedData q c d P F K)
ipra_subst conductorSum

/-- Evaluation at the conductor residues of a finer exact grid
reconstructs the same weighted periodization sum. -/
theorem conductor_sum (q c d P F K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] conductorSum q c d P F K ≐ residueSum q c d P K := by
  unfold conductorSum residueSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hr] with [hP, hF, hd] using [Syn.shift, subst_embeddedData, subst_params, subst_pairT]
  ipra_scope r sh Δ
  let z := params (sh q) (sh c) (sh d) (sh P)
  have col : Δ ⊢[PRAAx] column matrix r (fstT (pairT (sh K) z)) (sndT (pairT (sh K) z)) ≐
      column matrix r (sh K) z := by
    unfold column
    exact GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _) (congrPairT (.eqRefl r) (snd_pair _ _))
  exact (embedded_at (sh q) (sh c) (sh d) (sh P) (sh F) (sh K) r).eqTrans
    ((qmul_congr (.eqRefl _) (period_rescale (sh q) (sh c) (sh d) (sh P) (sh K) r (sh F) hP hF hd
      (le_of_lt hr))).eqTrans ((column_period (sh q) (sh c) (sh d) (sh P) (sh K) r).eqSymm.eqTrans col.eqSymm))

#print axioms conductor_sum
#print axioms residue_sum_as_positive_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSpatialFold
