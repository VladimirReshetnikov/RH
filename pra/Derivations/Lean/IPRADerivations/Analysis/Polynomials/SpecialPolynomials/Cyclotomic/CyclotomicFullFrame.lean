import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicIntertwining

/-! # Expanding a column of the frame operator

The compact operator stores the image of 1 in each output block.
Commutation with Z^l gives every other column. Consequently the
regular expansion of an operator column is the full product of
three regular matrices, including all source columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable
  (cyclotomicRow subst_cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (qt_trans qt_symm agrees agreesRow mulArgs product_right mul_at slices sliceArgs slices_at
    frame_columns_at slotArgs twoSided)
open CyclotomicTraceDerivative (integral_basis)
open QuadraticMonicBlocks (regular regular_first regularArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_full (B : QBody) (P U V x p s j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hs : Γ ⊢[PRAAx] lt s (V*phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((source B).cell s j (pairT p (frameArgs P U V x)))
      ((target B).cell s (j*phi P+zero) (pairT p (frameArgs P V U x))) := by
  have e := ZB.rowMajor_index V (phi P) s hs
  refine qt_trans ((source B).cell_congr _ e.andE₂.andE₂ (.eqRefl j)) ?_
  exact qt_trans (source_regular B P U V x p _ j _ hp e.andE₂.andE₁)
    (qt_symm (qt_trans (target_read B P V U x p _ _) ((regular B).cell_congr _
      e.andE₂.andE₂ (.eqRefl _))))

theorem full_first (A B : QBody) (T P U V x p t s j : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    let z := frameArgs P U V x
    Γ ⊢[PRAAx] QT.eqFm (twoSided (target A) basisInput (source B) (-ZT.ofNat T) (ZT.ofNat one)
      (U*phi P) (V*phi P) s j (pairT p z) (pairT p (pairT t z)) (pairT p z))
      ((full A B).cell s (j*phi P+zero) (fullArgs T P U V x p t)) := by
  intro z
  refine qt_trans ?_ (qt_symm (mul_at (target A) (basisInput.mul (target B)) (-ZT.ofNat T)
    (ZT.ofNat one) (U*phi P) s (j*phi P+zero) (pairT p z) (mulArgs (-ZT.ofNat T) (ZT.ofNat one)
      (V*phi P) (pairT p (pairT t z)) (pairT p (frameArgs P V U x)))))
  refine product_right _ _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hp] using [z,frameArgs,mulArgs,subst_args,subst_pairT,phi,ZT.subst_neg,ZT.subst_ofNat]
  ipra_scope i sh Δ
  let a := -ZT.ofNat (sh T)
  let b : ZT (n+1) := ZT.ofNat one
  refine qt_trans (mul_at basisInput (source B) a b _ _ _ _ _) (qt_trans ?_
    (qt_symm (mul_at basisInput (target B) a b _ _ _ _ _)))
  refine product_right _ _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hr] with [hp] using [subst_pairT,phi]
  exact source_full B _ _ _ _ _ _ _ hp hr

theorem input_first (W : QBody) (P V t y i h j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((inputMatrix W).cell (i*phi P+h) (j*phi P+zero) (inputArgs P V t y))
      (W.cell ((i*V+j)*phi P+h) t y) :=
  qt_trans (regular_first (slices W) _ _ _ _ _ _ _ (integral_basis P hp) hh)
    (slices_at W _ _ _ _ _)

def expansionArgs (T P U V x p t : PTm n) :=
  inputArgs P V t (pairT p (operatorArgs T P U V x))

theorem expansion_first (A B : QBody) (T P U V x p t s j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] QT.eqFm ((inputMatrix (operator A B)).cell s (j*phi P+zero)
      (expansionArgs T P U V x p t)) ((full A B).cell s (j*phi P+zero) (fullArgs T P U V x p t)) := by
  have d := ZB.rowMajor_index U (phi P) s hs
  have h := d.andE₂.andE₁
  refine qt_trans ((inputMatrix (operator A B)).cell_congr _ d.andE₂.andE₂ (.eqRefl _))
    (qt_trans ?_ (qt_symm ((full A B).cell_congr _ d.andE₂.andE₂ (.eqRefl _))))
  exact qt_trans (input_first _ _ _ _ _ _ _ _ hp h)
    (qt_trans (frame_columns_at _ _ _ _ _ _ _ _ _ _ _ _ _ hj h)
      (full_first A B T P U V x p t _ j hp))

theorem expansion_at (A B : QBody) (T P U V x p t s j l : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] lt t (U*V*phi P))
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j V) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((inputMatrix (operator A B)).cell s (j*phi P+l)
      (expansionArgs T P U V x p t)) ((full A B).cell s (j*phi P+l) (fullArgs T P U V x p t)) := by
  let w := sliceArgs (phi P) t (pairT p (operatorArgs T P U V x))
  have e := regular_respects (slices (operator A B)) (-ZT.ofNat T) (ZT.ofNat one) P U V l w hp hl
  refine columns_equal _ _ _ _ _ _ _ _ _ _ _ _ hp hl hs hj e (full_respects A B T P U V l x p t hp hl ht) ?_
  ipra_enter [hr] with [hp,hj] using [expansionArgs,inputArgs,fullArgs,operatorArgs,regularArgs,sliceArgs,slotArgs,frameArgs,
    subst_cyclotomicRow,phi,subst_pairT,mulArgs,subst_args,ZT.subst_neg,ZT.subst_ofNat]
  ipra_scope r sh Δ
  exact expansion_first A B (sh T) (sh P) (sh U) (sh V) (sh x) (sh p) (sh t) r (sh j) hp hr hj

theorem expansion (A B : QBody) (T P U V x p t : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] lt t (U*V*phi P)) :
    Γ ⊢[PRAAx] agrees (inputMatrix (operator A B)) (full A B) (U*phi P) (V*phi P)
      (expansionArgs T P U V x p t) (fullArgs T P U V x p t) := by
  unfold agrees agreesRow
  ipra_enter [hs,hr] with [hp,ht] using [expansionArgs,inputArgs,fullArgs,operatorArgs,regularArgs,
    sliceArgs,slotArgs,frameArgs,subst_cyclotomicRow,phi,subst_pairT,mulArgs,subst_args,
    ZT.subst_neg,ZT.subst_ofNat]
  ipra_scope [s,r] sh Δ
  have d := ZB.rowMajor_index (sh V) (phi (sh P)) r hr
  have e := expansion_at A B (sh T) (sh P) (sh U) (sh V) (sh x) (sh p) (sh t) s _ _
    hp ht hs d.andE₁ d.andE₂.andE₁
  exact qt_trans ((inputMatrix (operator A B)).cell_congr _ (.eqRefl s) d.andE₂.andE₂)
    (qt_trans e (qt_symm ((full A B).cell_congr _ (.eqRefl s) d.andE₂.andE₂)))

#print axioms source_full
#print axioms full_first
#print axioms input_first
#print axioms expansion_first
#print axioms expansion_at
#print axioms expansion

end LeanProofs.IPRA.Analysis.CyclotomicFrame
