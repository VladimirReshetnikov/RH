import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticTiles
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorPowerColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPowerActionGrid
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalAlgebra
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRegularAdjoint

/-! # A cyclotomic target tile from its unit column

Two commutation identities suffice. The cyclotomic generator recovers
all even columns and the quadratic companion recovers their partners.
Only the unit column has to be supplied as a quadratic coefficient row. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.QBody (tile tileArgs qt_trans)
open CyclotomicPowerColumn (baseTable subst_baseTable base_power cyclotomic_algebra)
open CyclotomicPowerMatrix (base_matrix_grid)
open RationalCyclicAction (commutes subst_commutes)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMatrixValuation (leftTensor subst_leftTensor)
open RationalQuadratic (actionGrid actionRow actionEntry subst_actionEntry action_of_image
  normAction_congr respectsCompanion subst_respectsCompanion actionMatrix action_matrix_eq)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat)
open RationalTensorPower (column_of_commutes commutes_entry_of_generator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P t D h l : PTm n}

def baseLift (P l : PTm n) := leftTensor (entry (baseTable P) l) (phi P) two

def targetTileArgs (P U V x p i j : PTm n) :=
  tileArgs (phi P) i j (pairT p (frameArgs P U V x))

ipra_subst baseLift [subst_leftTensor,subst_entry,subst_baseTable,phi]
ipra_subst targetTileArgs [tileArgs,frameArgs,subst_pairT,phi]

theorem target_tile_entry (A : QBody) (U V x p i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] lt h (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P))
    (comm : Γ ⊢[PRAAx] commutes D (baseLift P l) (phi P*two))
    (quad : Γ ⊢[PRAAx] respectsCompanion D t (phi P) (phi P))
    (first : Γ ⊢[PRAAx] matEq (colOfMat D zero (phi P*two))
      (A.rowVector (phi P) (pairT p x) (i*U+j)) (phi P*two) one) :
    Γ ⊢[PRAAx] actionEntry (tile (target A)) (-ZT.ofNat t) (ZT.ofNat one) D
      (targetTileArgs P U V x p i j) h l := by
  have col := column_of_commutes (cyclotomic_algebra hp).andE₁ hl Common.one_le_two comm first
  have grid := base_matrix_grid (-ZT.ofNat t) (ZT.ofNat one) hp hl
  have v := qt_trans (target_tile A P U V x p i j h l hh hl)
    (block_power A (-ZT.ofNat t) (ZT.ofNat one) P h l (i*U+j) (pairT p x) hp hh hl)
  unfold actionEntry
  exact matEq_trans (action_of_image A (i*U+j) (pairT p x) grid quad hh hl col)
    (matEq_of_eq (normAction_congr _ _ v).eqSymm)

theorem target_tile_grid (A : QBody) (U V x p i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (gen : Γ ⊢[PRAAx] commutes D (baseLift P one) (phi P*two))
    (quad : Γ ⊢[PRAAx] respectsCompanion D t (phi P) (phi P))
    (first : Γ ⊢[PRAAx] matEq (colOfMat D zero (phi P*two))
      (A.rowVector (phi P) (pairT p x) (i*U+j)) (phi P*two) one) :
    Γ ⊢[PRAAx] actionGrid (tile (target A)) (-ZT.ofNat t) (ZT.ofNat one) D
      (targetTileArgs P U V x p i j) (phi P) (phi P) := by
  unfold actionGrid actionRow
  ipra_enter [hh,hl] with [hp,gen,quad,first] using [subst_actionEntry,subst_targetTileArgs,
    subst_commutes,subst_baseLift,subst_respectsCompanion,subst_matEq,subst_colOfMat,
    QBody.subst_rowVector,subst_pairT,phi]
  ipra_scope [r,c] sh Δ shifting [U,V,x,p,i,j]
  exact target_tile_entry A U' V' x' p' i' j' hp hh hl
    (commutes_entry_of_generator (cyclotomic_algebra hp).andE₁ (base_power hp) gen hl) quad first

theorem target_tile_matrix (A : QBody) (U V x p i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (gen : Γ ⊢[PRAAx] commutes D (baseLift P one) (phi P*two))
    (quad : Γ ⊢[PRAAx] respectsCompanion D t (phi P) (phi P))
    (first : Γ ⊢[PRAAx] matEq (colOfMat D zero (phi P*two))
      (A.rowVector (phi P) (pairT p x) (i*U+j)) (phi P*two) one) :
    Γ ⊢[PRAAx] matEq D
      (actionMatrix (tile (target A)) (-ZT.ofNat t) (ZT.ofNat one) (phi P) (phi P)
        (targetTileArgs P U V x p i j)) (phi P*two) (phi P*two) :=
  action_matrix_eq (target_tile_grid A U V x p i j hp gen quad first)

/-- Only the supplied column codes need denominator one. Their values
may coincide with the unit columns of differently encoded matrices. -/
theorem target_tile_from_columns (W : PTm 2) (U V x p i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (gen : Γ ⊢[PRAAx] commutes D (baseLift P one) (phi P*two))
    (quad : Γ ⊢[PRAAx] respectsCompanion D t (phi P) (phi P))
    (first : Γ ⊢[PRAAx] matEq (colOfMat D zero (phi P*two))
      (inst2 W (i*U+j) (pairT p x)) (phi P*two) one)
    (int : Γ ⊢[PRAAx] integerRect (inst2 W (i*U+j) (pairT p x)) (phi P*two) one) :
    Γ ⊢[PRAAx] actionGrid (tile (target (QBody.fromColumns W))) (-ZT.ofNat t) (ZT.ofNat one) D
      (targetTileArgs P U V x p i j) (phi P) (phi P) := by
  ipra_rw [mul_comm (phi P) two] at int using [subst_integerRect]
  have read := QBody.from_columns_at W (phi P) (pairT p x) (i*U+j) int
  ipra_rw [mul_comm two (phi P)] at read using [subst_matEq]
  exact target_tile_grid _ U V x p i j hp gen quad (matEq_trans first (matEq_symm read))

#print axioms target_tile_entry
#print axioms target_tile_grid
#print axioms target_tile_matrix
#print axioms target_tile_from_columns

end LeanProofs.IPRA.Analysis.CyclotomicFrame
