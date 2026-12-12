import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexPrimeTests

/-! Price each inverse via the first-column Cramer minors of the
forward multiplication action. A zero minor costs nothing. -/

set_option autoImplicit false
set_option maxHeartbeats 145000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open RationalArithmetic (multiply_guard)
open RationalMonicScalarNorm (multiplicationMatrix norm_nonzero_of_full_rank)
open RationalPrimeValuation (nonzero value ratio value_multiply value_ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (rows subst_rows)
open TerminalIndexEffective (request)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalInverseColumn (regular inverse subst_inverse read_at)
open TerminalLocalMinor (test subst_test coordinate)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedLocal (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pay (p c x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] nonzero x ⟶ zle (-ZT.ofNat c) (value p x)) :
    Γ ⊢[PRAAx] weighted p (ratio p c zero) x := by
  apply TerminalIndexedValuation.integral_of_nonnegative _ _ hp (multiply_guard _ _)
  ipra_enter [hn] with [hp,h]
  have hx := (TerminalIndexedFactors.factors _ _ hn).andE₂
  have v := value_ratio p c zero hp
  have e := value_multiply p _ _ hp v.andE₁ hx
  have u : _ ⊢[PRAAx] ZT.eq (value p (ratio p c zero)) (ZT.ofNat c) := v.andE₂
  ipra_zle zsl (h.impE hx) with ZT.toZ_eq e.andE₂ + ZT.toZ_eq u

def minors (p B m c : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ test (Syn.shift p) (Syn.shift B) (unit (Syn.shift m))
    (Syn.shift m) (var 0) zero (-ZT.ofNat (Syn.shift c)))

ipra_subst minors [subst_test,subst_unit,Syn.subst_shift,Syn.shift_subst]

theorem inverse_digits (p B m c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (h : Γ ⊢[PRAAx] minors p B m c) :
    Γ ⊢[PRAAx] TerminalWeightedCompanion.rows p (ratio p c zero) (rows (inverse B m) m) m := by
  unfold TerminalWeightedCompanion.rows
  ipra_enter [hi] with [hp,hn,h] using [Fermat.subst_prime,subst_rows,subst_inverse,
    RationalPrimeValuation.subst_ratio,RationalPrimeValuation.subst_nonzero,
    RationalScalarDeterminantGaussianEmbedding.subst_determinant,subst_minors]
  ipra_scope i sh Δ shifting [p,B,m,c]
  have j := slot_range m' i hi
  ipra_specialize h at (slot m' i) as t with [j] using [minors,subst_test,subst_unit]
  have b := coordinate p' B' (unit m') m' _ zero (-ZT.ofNat c') hp hn j
    (le_trans (Common.one_le_succ _) hi) t
  exact TerminalWeightedLocal.congr _ (.eqRefl _) (read_at _ _ _ hi) (pay _ _ _ hp b)

theorem paid_of_minors (s : SourceData) (τ h : PTm 1) (a : Data n) (k p x A d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (rk : Γ ⊢[PRAAx] regular (multiplicationMatrix a.F (det a k A d) a.degree) a.degree)
    (t : Γ ⊢[PRAAx] minors p (multiplicationMatrix a.F (det a k A d) a.degree)
      a.degree (request s one τ h p x)) :
    Γ ⊢[PRAAx] paid s τ h a k p x A d := by
  have nz := norm_nonzero_of_full_rank a.F (det a k A d) a.degree rk
  exact inverse_digits _ _ _ _ hp (RationalDeterminantPrimeProduct.determinant_numerator_positive
    (multiplicationMatrix a.F (det a k A d) a.degree) a.degree nz) t

theorem branch_of_minors (s : SourceData) (τ h r : PTm 1) (a : Data n) (p x L R A d B e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
      (scalarAt r x) a.modulus a.degree L R a.rowCount a.columnCount a.entryDegree)
    (f : Γ ⊢[PRAAx] identity a (scalarAt r x) L R A d B e)
    (hy : Γ ⊢[PRAAx] nonsingular a L R)
    (l : Γ ⊢[PRAAx] minors p (multiplicationMatrix a.F (det a (scalarAt r x) A d) a.degree)
      a.degree (request s one τ h p x))
    (b : Γ ⊢[PRAAx] minors p (multiplicationMatrix a.F (det a (scalarAt r x) B e) a.degree)
      a.degree (request s one τ h p x)) :
    Γ ⊢[PRAAx] branch s τ h r a p x L R A d B e := by
  have rk := ranks a (scalarAt r x) L R A d B e hm f hy
  have t := paid_of_minors s τ h a (scalarAt r x) p x A d hp rk.andE₁ l
  have u := paid_of_minors s τ h a (scalarAt r x) p x B e hp rk.andE₂.andE₁ b
  exact .andI cols (.andI f (.andI hy (.andI t u)))

#print axioms branch_of_minors
#print axioms inverse_digits
#print axioms paid_of_minors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
