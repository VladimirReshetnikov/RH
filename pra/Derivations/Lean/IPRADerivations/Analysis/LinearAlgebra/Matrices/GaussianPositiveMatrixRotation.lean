import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRectangularExponent
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianDiagonalRotation

/-! # A rectangular matrix with positive rotation weights

The phase on cell (a,b) is z^(1+a+b). A row-major scan pairs this
cell with cell (b,a) of the second rectangular block. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open GaussianMinorProjection (count count_at)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalReciprocal (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B a b : PTm n}

private def twistCell : PTm 3 :=
  qmul (power (fstT (var 2)) (succ (var 0 + var 1)))
    (cell (sndT (var 2)) (var 0) (var 1))

def twist (X A B z : PTm n) := table twistCell A B (pairT z X)
ipra_subst twist

theorem twist_at (X z : PTm n) (ha : Γ ⊢[PRAAx] lt a A) (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] cell (twist X A B z) a b ≐ qmul (power z (succ (a+b))) (cell X a b) := by
  refine (table_lookup twistCell A B (pairT z X) a b ha hb).eqTrans ?_
  ipra_eval! [twistCell,subst_cell,subst_qmul,subst_power]

private def term (X W a b : PTm n) := qmul (cell X a b) (cell W b a)
ipra_subst term

private theorem term_congr (X W : PTm n) {a' b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] term X W a b ≐ term X W a' b' := by
  ipra_congr_app term [.eqRefl X,.eqRefl W,ha,hb]

def coefficient (X W B : PTm 1) : PTm 2 :=
  let d := inst1 (count B) (var 1)
  term (inst1 X (var 1)) (inst1 W (var 1)) (quo (var 0) d) (rem (var 0) d)

theorem coefficient_at (X W B : PTm 1) (j i x a : PTm n) (hb : Γ ⊢[PRAAx] lt b (inst1 B x)) :
    let y := pairT j (pairT i x)
    Γ ⊢[PRAAx] inst2 (coefficient X W B) (inst1 B x*a+b) y ≐
      qmul (cell (inst1 X y) a b) (cell (inst1 W y) b a) := by
  intro y
  have e := count_at (Γ := Γ) B j i x
  have p := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hb))
    (.eqRefl (inst1 B x*a+b)) hb
  simp only [inst2,coefficient,subst_term,quo,rem,subst_ap2,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact term_congr (inst1 X y) (inst1 W y) ((congrAp2 quoF (.eqRefl _) e).eqTrans p.andE₁)
    ((congrAp2 remF (.eqRefl _) e).eqTrans p.andE₂)

#print axioms twist_at
#print axioms coefficient_at

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
