import IPRADerivations.Algebra.QuadraticFrameCancellation
import IPRADerivations.Algebra.QuadraticLocalRow
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFullFrame

/-! # Recovering a coefficient by reversing both frames

To recover the coefficient at (i,j,h), test one row of the
target product and one column of the source product. Their
scales multiply. The two tests imply the inverse identity on
every column of the compact operator, modulo any positive K. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (qt_trans qt_symm product selectRow unitArgs selector selector_at two_sided_congr
    basisRow basisColumn blocks_at twoSided cancel_frame congr_of_eq congr_trans localRow
    localArgs local_product slotArgs subst_basisRow subst_basisColumn)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basis_first (e : ZT n) (P U V x p t i j h : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] lt t (U*V*phi P))
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      (scale e (basisInput.cell (i*phi P+h) (j*phi P+zero) (pairT p (pairT t (frameArgs P U V x)))))
      (selector e ((i*V+j)*phi P+h) t) := by
  let s := (i*V+j)*phi P+h
  have b := basis_regular (ZT.ofNat zero) (ZT.ofNat zero) P U V x p t _ _ hp ht
    (Order.mul_add_lt_mul hi hh) (Order.mul_add_lt_mul hj (le_trans (Common.one_le_succ _) hh))
  have r := input_first selectRow.transpose P V one (unitArgs t) i h j hp hh
  have c := qt_trans (Γ := Γ) (selectRow.transpose_at one s (unitArgs t)) (selector_at (ZT.ofNat one) t s)
  have u := qt_trans (qt_symm b) (qt_trans r c)
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [scale,ZT.toZ_mul,ZT.toZ_eq u.andE₁,ZT.toZ_eq u.andE₂] <;>
    simp [selector,ZT.toZ_mul,ZT.toZ_ofNat,s,natEq (eqb_comm ((i*V+j)*phi P+h) t)]

def inverseTests (R A B D : QBody) (e f : ZT n) (T P U V x K p i j h : PTm n) :=
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  let r := pairT p (frameArgs P U V x)
  let z := pairT p (frameArgs P V U x)
  basisRow (target R) (target A) a b e K (U*phi P) (U*phi P) (i*phi P+h) (i*phi P+h) r r ⋏
    basisColumn (target B) (source D) a b f K (V*phi P) j (j*phi P+zero) z r

ipra_subst inverseTests [subst_basisRow,subst_basisColumn,frameArgs,subst_pairT,phi,
  ZT.subst_neg,ZT.subst_ofNat]

theorem composite (R A B D : QBody) (T P U V x p t i j h : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] lt t (U*V*phi P))
    (hj : Γ ⊢[PRAAx] lt j V) (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    let z := pairT p (operatorArgs T P U V x)
    let u := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] QT.eqFm
      (product (operator R D) (operator A B) (-ZT.ofNat T) (ZT.ofNat one) (U*V*phi P)
        ((i*V+j)*phi P+h) t z z)
      (twoSided (target R) (full A B) (source D) (-ZT.ofNat T) (ZT.ofNat one)
        (U*phi P) (V*phi P) (i*phi P+h) j u (fullArgs T P U V x p t) u) := by
  intro z u
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  have d := evaluate R D (operator A B) T P U V x t z p i j h hp hj hh
  exact qt_trans (qt_symm (blocks_at (operator R D) (operator A B) a b (phi P)
    (U*V*phi P) t (operatorArgs T P U V x) z p (i*V+j) h))
    (qt_trans d (two_sided_congr (target R) _ _ (source D) a b _ _ _ _ u _ _ u
      (expansion A B T P U V x p t hp ht)))

theorem inverse_entry (R A B D : QBody) (e f : ZT n) (T P U V x K p i j h t : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (ht : Γ ⊢[PRAAx] lt t (U*V*phi P))
    (g : Γ ⊢[PRAAx] inverseTests R A B D e f T P U V x K p i j h) :
    let z := operatorArgs T P U V x
    let s := (i*V+j)*phi P+h
    Γ ⊢[PRAAx] QBody.congr
      (product (localRow (operator R D)) (operator A B) (-ZT.ofNat T) (ZT.ofNat one) (U*V*phi P)
        p t (localArgs s z) (pairT p z)) (selector (e*f) s t) K := by
  intro z s
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  let u := frameArgs P U V x
  have c := cancel_frame (target R) (target A) basisInput (target B) (source D) a b e f K
    (U*phi P) (V*phi P) (i*phi P+h) j (j*phi P+zero) (pairT p u) (pairT p u)
    (pairT p (pairT t u)) (pairT p (frameArgs P V U x)) (pairT p u) hk
    (Order.mul_add_lt_mul hi hh) (Order.mul_add_lt_mul hj (le_trans (Common.one_le_succ _) hh))
    g.andE₁ g.andE₂
  have r := local_product (Γ := Γ) (operator R D) (operator A B) a b (U*V*phi P) p t s z z
  exact congr_trans (congr_of_eq hk (qt_trans r (composite R A B D T P U V x p t i j h hp ht hj hh)))
    (congr_trans c (congr_of_eq hk (basis_first (e*f) P U V x p t i j h hp ht hi hj hh)))

theorem inverse_row (R A B D : QBody) (e f : ZT n) (T P U V x K p i j h : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (g : Γ ⊢[PRAAx] inverseTests R A B D e f T P U V x K p i j h) :
    let z := operatorArgs T P U V x
    let s := (i*V+j)*phi P+h
    Γ ⊢[PRAAx] basisRow (localRow (operator R D)) (operator A B) (-ZT.ofNat T) (ZT.ofNat one)
      (e*f) K (U*V*phi P) (U*V*phi P) p s (localArgs s z) (pairT p z) := by
  intro z s
  unfold basisRow
  ipra_enter [ht] with [hp,hk,hi,hj,hh,g] using [z,s,operatorArgs,frameArgs,slotArgs,localArgs,
    subst_inverseTests,subst_pairT,phi,Algebra.QuadraticPrincipalIdeal.liftZ,ZT.subst_neg,
    ZT.subst_ofNat,ZT.subst_mul]
  ipra_scope t sh Δ
  exact inverse_entry R A B D _ _ (sh T) (sh P) (sh U) (sh V) (sh x) (sh K) (sh p) (sh i) (sh j)
    (sh h) t hp hk hi hj hh ht g

#print axioms basis_first
#print axioms composite
#print axioms inverse_entry
#print axioms inverse_row

end LeanProofs.IPRA.Analysis.CyclotomicFrame
