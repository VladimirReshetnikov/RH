import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedPaths
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMetric

/-! A single supported response contributes its squared Weyl norm
times the squared norm of its actual coefficient. Sum those
responses with the sharp support-count-squared allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedEnergy

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFiniteSumSquaredNorm (normBody norm_term)
open GaussianGridSumSquaredNorm (squareGrid column_square row_energy_uniform_bound)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFubini (column columnBody column_entry)
open GaussianRationalMetric (qnormSq)
open GaussianRationalProductWitness (qnormSq_congr norm_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr rationalEq_congr)
open RationalArithmetic (multiply)
open RationalConvexSecants (scale)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open TerminalGeneratorProjection (target)
open TerminalGoodProjectionNorm (groupEntry)
open TerminalRestrictedPaths (weights paths weight_at)
open TerminalRowGramDiagonal (diagonalValue)
open TerminalRowGramHadamardSchedule (columnCaps)
open TerminalThetaPolynomial (support)
open private unit_norm_at group_entry_at row_energy_read from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalGoodProjectionNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

theorem weighted (A C b j : PTm n) :
    Γ ⊢[PRAAx] fstT (column (squareGrid groupEntry) j b (pairT A C)) ≐
      multiply (qnormSq (cell C j zero)) (diagonalValue w A b zero j) := by
  let d := pairT A (pairT zero (pairT j j))
  let S := TerminalRowGramDiagonal.normBody w
  let P := qnormSq (cell C j zero)
  refine (column_square groupEntry j b (pairT A C)).eqTrans
    (Prf.eqTrans ?_ (sum_homogeneous S b P d))
  refine RationalFiniteSum.sum_ext (normBody (columnBody groupEntry)) (scaledBody S) b
    (pairT j (pairT A C)) (pairT P d) ?_
  dsimp only [d,P]
  ipra_enter [hu] using [norm_term]
  ipra_scope u sh Δ shifting [A,C,j]
  let d' := pairT A' (pairT zero (pairT j' j'))
  let P' := qnormSq (cell C' j' zero)
  have left := qnormSq_congr ((column_entry (Γ := Δ) groupEntry u j' (pairT A' C')).eqTrans
    (group_entry_at A' C' u j'))
  have right := (scaled_term (Γ := Δ) S u P' d').eqTrans
    (multiply_congr (.eqRefl _) (unit_norm_at A' j' u))
  have eq := left.eqTrans ((norm_multiply _ _).eqTrans (multiply_commutative _ _))
  rw [GaussianRationalFubini.column_body_at] at eq
  exact rationalEq_congr eq.eqSymm right.eqSymm (.eqRefl _)

def contribution (F U m i b N X t x : PTm n) :=
  multiply (qnormSq (target (cell (support U) x zero) m i))
    (diagonalValue w (paths (matrix F b N) U m i b N X t) b zero x)

def caps (F U m i b N X t H : PTm n) := Fm.all (lt (var 0) (Syn.shift X) ⟶
  rationalLE (contribution (Syn.shift F) (Syn.shift U) (Syn.shift m) (Syn.shift i)
    (Syn.shift b) (Syn.shift N) (Syn.shift X) (Syn.shift t) (var 0)) (Syn.shift H))

def allCaps (F U m i b N G X H : PTm n) := Fm.all (lt (var 0) (Syn.shift G) ⟶
  caps (Syn.shift F) (Syn.shift U) (Syn.shift m) (Syn.shift i)
    (Syn.shift b) (Syn.shift N) (Syn.shift X) (var 0) (Syn.shift H))

ipra_subst contribution
ipra_subst caps [Syn.subst_shift,Syn.shift_subst]
ipra_subst allCaps [Syn.subst_shift,Syn.shift_subst]

theorem combined (F U m i b N G X H : PTm n)
    (hH : Γ ⊢[PRAAx] RationalNormalForm.wellFormed H)
    (h : Γ ⊢[PRAAx] allCaps F U m i b N G X H) :
    Γ ⊢[PRAAx] TerminalRestrictedMetric.energy F U m i b N G X (scale (X*X) H) := by
  unfold TerminalRestrictedMetric.energy columnCaps
  ipra_enter [ht] with [hH,h] using [scale,RationalArithmetic.subst_multiply,GaussianRationalSyntheticBounds.subst_natCode]
  ipra_scope t sh Δ shifting [F,U,m,i,b,N,G,X,H]
  let A := matrix F' b' N'
  let V := paths A U' m' i' b' N' X' t
  let C := weights U' m' i' X'
  have read := (row_energy_read (Γ := Δ) V C b' X').eqTrans
    (TerminalRestrictedPaths.energy A U' m' i' b' N' G' X' t ht).eqSymm
  refine rationalLE_congr read (.eqRefl _) (row_energy_uniform_bound groupEntry b' X' (pairT V C) H' hH ?_)
  ipra_specialize h at t as onePath with [ht] using [allCaps]
  dsimp only [GaussianGridSumSquaredNorm.columnEnergyCaps,V,C,A]
  ipra_enter [hx] with [onePath]
  ipra_scope x sh₂ Ω shifting [F',U',m',i',b',N',X',t]
  ipra_specialize onePath at x as p with [hx] using [caps]
  let V₂ := paths (matrix F'' b'' N'') U'' m'' i'' b'' N'' X'' t'
  have e := (weighted (Γ := Ω) V₂ (weights U'' m'' i'' X'') b'' x).eqTrans
    (multiply_congr (qnormSq_congr (weight_at U'' m'' i'' X'' x hx)) (.eqRefl _))
  exact rationalLE_congr e.eqSymm (.eqRefl _) p

#print axioms weighted
#print axioms combined

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedEnergy
