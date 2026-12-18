import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRectangle

/-! # Addition and multiplication of packed rectangular matrices

Addition is the word operation on the flattened coefficient list.
A product entry is the remainder of an ordinary dot product. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (padd_lt padd_coef)
open LeanProofs.IPRA.Algebra.WordTranslations (plus subst_plus)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m k i j : PTm n}

def add (p m k A B : PTm n) := plus p (k*m) A B

def args (p m l A B : PTm n) := pairT (pairT p (pairT m l)) (pairT A B)

def factor : PTm 2 :=
  let ij := fstT (var 1)
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  let p := fstT a
  entry p (fstT (sndT a)) (fstT b) (fstT ij) (var 0) *
    entry p (sndT (sndT a)) (sndT b) (var 0) (sndT ij)

def dot (p m l A B i j : PTm n) := ap2 (sumF factor) l (pairT (pairT i j) (args p m l A B))

def productBody : PTm 3 :=
  ap2 (sumF factor) (sndT (sndT (fstT (var 2)))) (pairT (pairT (var 1) (var 0)) (var 2))

def mul (p m l k A B : PTm n) := pack productBody p m k (args p m l A B)

ipra_subst add [subst_plus]
ipra_subst args
ipra_subst dot [subst_args]
ipra_subst mul [subst_pack,subst_args]

theorem add_lt (m k A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (add p m k A B) (size p m k) :=
  lt_congr (.eqRefl _) (size_eq _ _ _).eqSymm (padd_lt p (k*m) A B hp)

theorem add_at (A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry p m (add p m k A B) i j ≐ rem (entry p m A i j + entry p m B i j) p :=
  padd_coef p (k*m) A B hp (pair_lt hj hi)

theorem factor_at (p m l A B i j a : PTm n) :
    Γ ⊢[PRAAx] inst2 factor a (pairT (pairT i j) (args p m l A B)) ≐
      entry p m A i a * entry p l B a j := by
  unfold args
  ipra_eval [factor,subst_entry]

theorem productBody_at (p m l A B i j : PTm n) :
    Γ ⊢[PRAAx] inst3 productBody j i (args p m l A B) ≐ dot p m l A B i j := by
  unfold dot args
  ipra_eval [productBody]

theorem mul_lt (m l k A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (mul p m l k A B) (size p m k) := pack_lt _ _ _ _ hp

theorem mul_at (l A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry p m (mul p m l k A B) i j ≐ rem (dot p m l A B i j) p :=
  (pack_at _ _ hp hi hj).eqTrans (congrAp2 remF (productBody_at _ _ _ _ _ _ _) (.eqRefl _))

#print axioms add_at
#print axioms mul_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
