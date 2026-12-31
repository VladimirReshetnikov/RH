import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPolynomialInverse

/-! # Two polynomial inverse identities imply every inverse row

Each of the two identities is tested only on the constant
vectors. Together they give the required congruence for every
coordinate of the full rectangular input. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)
open LeanProofs.IPRA.QBody
  (basisRow basis_row_scale localRow localArgs selector product termArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowEntry (R A : QBody) (a b e : ZT n) (m K s z t : PTm n) :=
  QBody.congr (product R A a b m s t z z) (selector e s t) K

ipra_subst rowEntry [QBody.congr,product,QBody.sum,termArgs,selector,subst_remainder,
  ZB.subst_sum,subst_args,subst_pairT,ZT.subst_mul,ZT.subst_ofNat,subst_eqb]

theorem inverse_target (R A : QBody) (a b e : ZT n) (P U V x K p i h : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] lt i U) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (g : Γ ⊢[PRAAx] inverseColumns R A a b e P U V x K p) :
    let z := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] basisRow (target R) (target A) a b e K (U*phi P) (U*phi P)
      (i*phi P+h) (i*phi P+h) z z := by
  intro z
  unfold basisRow
  ipra_enter [ht] with [hp,hk,hi,hh,g] using [z,frameArgs,phi,subst_pairT,subst_inverseColumns]
  ipra_scope t sh Δ
  have d := ZB.rowMajor_index (sh U) (phi (sh P)) t ht
  change Δ ⊢[PRAAx] rowEntry (target R) (target A) (liftZ a) (liftZ b) (liftZ e)
    (sh U*phi (sh P)) (sh K) (sh i*phi (sh P)+sh h)
    (pairT (sh p) (frameArgs (sh P) (sh U) (sh V) (sh x))) t
  ipra_rw [d.andE₂.andE₂] using [subst_rowEntry]
  exact inverse_coefficient R A _ _ _ _ _ _ _ _ _ _ _ _ _ hp hk hi d.andE₁ hh d.andE₂.andE₁ g

def frameTests (R A B D : QBody) (e f : ZT n) (T P U V x K p : PTm n) :=
  let a := -ZT.ofNat T
  let b : ZT n := ZT.ofNat one
  inverseColumns R A a b e P U V x K p ⋏ inverseColumns B D a b f P V U x K p

ipra_subst frameTests [subst_inverseColumns,ZT.subst_neg,ZT.subst_ofNat]

theorem frame_inverse (R A B D : QBody) (e f c : ZT n) (T P U V x K p i j h : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (he : Γ ⊢[PRAAx] ZT.eq (e*f) c)
    (g : Γ ⊢[PRAAx] frameTests R A B D e f T P U V x K p) :
    let z := operatorArgs T P U V x
    let s := (i*V+j)*phi P+h
    Γ ⊢[PRAAx] basisRow (localRow (operator R D)) (operator A B) (-ZT.ofNat T) (ZT.ofNat one)
      c K (U*V*phi P) (U*V*phi P) p s (localArgs s z) (pairT p z) := by
  intro z s
  have r := inverse_target R A _ _ _ _ _ _ _ _ _ _ _ hp hk hi hh g.andE₁
  have d := inverse_column B D _ _ _ _ _ _ _ _ _ _ g.andE₂ hj
  exact basis_row_scale _ _ _ _ _ _ _ _ _ _ _ _ _ hk he
    (inverse_row R A B D e f T P U V x K p i j h hp hk hi hj hh (.andI r d))


theorem flat_inverse (R A B D : QBody) (e f c : ZT n) (T P U V x K p t : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) (ht : Γ ⊢[PRAAx] lt t (U*V*phi P))
    (he : Γ ⊢[PRAAx] ZT.eq (e*f) c)
    (g : Γ ⊢[PRAAx] frameTests R A B D e f T P U V x K p) :
    let z := operatorArgs T P U V x
    Γ ⊢[PRAAx] basisRow (localRow (operator R D)) (operator A B) (-ZT.ofNat T) (ZT.ofNat one)
      c K (U*V*phi P) (U*V*phi P) p t (localArgs t z) (pairT p z) := by
  intro z
  have s := ZB.rowMajor_index (U*V) (phi P) t ht
  have q := ZB.rowMajor_index U V _ s.andE₁
  have r := s.andE₂.andE₂.eqTrans (congrAdd (congrMul q.andE₂.andE₂ (.eqRefl _)) (.eqRefl _))
  ipra_rw [r] using [QBody.subst_basisRow,localArgs,subst_pairT]
  exact frame_inverse R A B D e f c T P U V x K p _ _ _ hp hk q.andE₁ q.andE₂.andE₁ s.andE₂.andE₁ he g

#print axioms inverse_target
#print axioms frame_inverse
#print axioms flat_inverse

end LeanProofs.IPRA.Analysis.CyclotomicFrame
