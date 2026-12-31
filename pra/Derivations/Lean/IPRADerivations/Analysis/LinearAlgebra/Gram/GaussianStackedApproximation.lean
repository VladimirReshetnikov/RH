import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedNorm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianApproximation
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.RationalRowSpanGaussianEmbedding


/-! A rectangular filling matrix acts on each labelled class block.
Only its rational entries are bounded. The same exact filling is
used on the source and solver sides, so it adds no independent error. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorFilling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_product_one_left)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianScalarColumnSelection (cell_congr)
open RationalGaussianEmbedding (embed)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open TerminalGeneratorProjection (approx accumulate transport)
open TerminalSourceShortNorm (stackedRows stacked_row_at classRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (X Y k E B R t : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  approx (cell (Syn.shift X) (Syn.shift t) (var 0)) (cell (Syn.shift Y) (Syn.shift t) (var 0))
    (Syn.shift E) (Syn.shift B) (Syn.shift R))

def rect (X Y b k E B R : PTm n) := Fm.all (lt (var 0) (Syn.shift b) ⟶
  row (Syn.shift X) (Syn.shift Y) (Syn.shift k) (Syn.shift E) (Syn.shift B) (Syn.shift R) (var 0))

def classes (X Y c N k E B R : PTm n) := Fm.all (lt (var 0) (Syn.shift c) ⟶
  rect (entry (Syn.shift X) (var 0)) (entry (Syn.shift Y) (var 0)) (Syn.shift N) (Syn.shift k)
    (Syn.shift E) (Syn.shift B) (Syn.shift R))

def line (F N K r : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  bounded (embed (cell (Syn.shift F) (Syn.shift r) (var 0))) (Syn.shift K) one)

def filling (F b N K : PTm n) := Fm.all (lt (var 0) (Syn.shift b) ⟶
  line (Syn.shift F) (Syn.shift N) (Syn.shift K) (var 0))

def filled (F X c b N k : PTm n) := stackedRows (matrix F b N) X c b N k

ipra_subst row [Syn.subst_shift,Syn.shift_subst]
ipra_subst rect [Syn.subst_shift,Syn.shift_subst]
ipra_subst classes [Syn.subst_shift,Syn.shift_subst]
ipra_subst line [Syn.subst_shift,Syn.shift_subst]
ipra_subst filling [Syn.subst_shift,Syn.shift_subst]
ipra_subst filled

theorem at_cell {X Y b k E B R t j : PTm n} (h : Γ ⊢[PRAAx] rect X Y b k E B R)
    (ht : Γ ⊢[PRAAx] lt t b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] approx (cell X t j) (cell Y t j) E B R := by
  ipra_specialize h at t as r with [ht] using [rect]
  ipra_elim r at j with [hj] using [row]

theorem scale {w x y E B R K : PTm n} (hR : Γ ⊢[PRAAx] le one R)
    (hw : Γ ⊢[PRAAx] bounded w K one) (e : Γ ⊢[PRAAx] approx x y E B R) :
    Γ ⊢[PRAAx] approx (qmul w x) (qmul w y) (K*E) (K*B) R :=
  .andI (bound_congr (multiplication_difference _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left hR hw e.andE₁)) (bounded_product_one hw e.andE₂)

theorem at_class (F X Y b N k E B R K p r j : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hf : Γ ⊢[PRAAx] filling F b N K)
    (h : Γ ⊢[PRAAx] rect (entry X p) (entry Y p) N k E B R)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] approx (cell (classRows (matrix F b N) X b N k p) r j)
      (cell (classRows (matrix F b N) Y b N k p) r j) (N*(K*E)) (N*(K*B)) R := by
  refine transport (right_map_cell _ _ b N k r j hr hj) (right_map_cell _ _ b N k r j hr hj) ?_
  unfold scalarDot
  refine accumulate _ _ _ _ _ _ _ _ hR ?_
  ipra_specialize hf at r as a with [hr] using [filling]
  ipra_enter [hi] with [a,h,hR,hr,hj]
  ipra_scope i sh Δ shifting [F,b,N,r]
  ipra_specialize a at i as w with [hi] using [line]
  have v := bound_congr (matrix_lookup F' b' N' r' i hr hi).eqSymm (.eqRefl _) (.eqRefl _) w
  exact transport (scalar_body_at _ _ _ _ _) (scalar_body_at _ _ _ _ _)
    (scale hR v (at_cell h hi hj))

theorem at_row (F X Y c b N k E B R K t j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hR : Γ ⊢[PRAAx] le one R)
    (hf : Γ ⊢[PRAAx] filling F b N K) (h : Γ ⊢[PRAAx] classes X Y c N k E B R)
    (ht : Γ ⊢[PRAAx] lt t (b*c)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] approx (cell (filled F X c b N k) t j) (cell (filled F Y c b N k) t j)
      (N*(K*E)) (N*(K*B)) R := by
  have pos := Common.pos_of_one_le hb
  have qr := div_mod_at (x := t) pos
  have hp := Division.quo_lt_of_lt_mul pos ht
  ipra_specialize h at (quo t b) as block with [hp] using [classes]
  have read (U : PTm n) := (cell_congr (.eqRefl (filled F U c b N k)) qr.andE₁ (.eqRefl j)).eqTrans
    (stacked_row_at _ _ c b N k _ _ j hb hp qr.andE₂ hj)
  exact transport (read X) (read Y) (at_class _ _ _ _ _ _ _ _ _ _ _ _ _ hR hf block qr.andE₂ hj)

theorem rows (F X Y c b N k E B R K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hR : Γ ⊢[PRAAx] le one R)
    (hf : Γ ⊢[PRAAx] filling F b N K) (h : Γ ⊢[PRAAx] classes X Y c N k E B R) :
    Γ ⊢[PRAAx] rect (filled F X c b N k) (filled F Y c b N k) (b*c) k (N*(K*E)) (N*(K*B)) R := by
  unfold rect row
  ipra_enter [ht,hj] with [hb,hR,hf,h]
  exact at_row _ _ _ _ _ _ _ _ _ _ _ _ _ hb hR hf h ht hj

#print axioms at_class
#print axioms rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorFilling
