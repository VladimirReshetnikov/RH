import IPRADerivations.Foundations.SignedDotLinearity
import IPRADerivations.Foundations.SignedSymmetricAction

/-! # A quadratic trace pairing over a symmetric integer matrix

Suppose a = (r−1)b + Pu, Ra = Pz and Rb = Pv on the appropriate
columns. Expand the numerator before division. This keeps all of
the identities valid over integers, including negative coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra

open LeanProofs.IPRA.ZB (action actionArgs dot multiple combination symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (R a b : ZB) (N p t x y : PTm n) :=
  dot (action R a) a N (actionArgs N p x) y +
  dot (action R a) b N (actionArgs N p x) y +
  ZT.ofNat t * dot b (action R b) N x (actionArgs N p y)

ipra_subst numerator [ZB.subst_dot,ZB.subst_actionArgs,ZT.subst_ofNat,ZT.subst_mul,ZT.subst_add]

def split (a b u : ZB) (N P r x : PTm n) :=
  combination a b u N x x x (ZT.ofNat r - ZT.ofNat one) (ZT.ofNat P)

def dual (R a z : ZB) (N p P x : PTm n) :=
  multiple (action R a) z N (actionArgs N p x) x (ZT.ofNat P)

def expanded (b u z v : ZB) (N P r t x y : PTm n) :=
  ZT.ofNat (P*P) * dot z u N x y +
  ZT.ofNat (P*P*r) * dot u v N x y +
  ZT.ofNat P * (ZT.ofNat r * ZT.ofNat r - ZT.ofNat r + ZT.ofNat t) * dot b v N x y

theorem expansion (R a b u z v : ZB) (N p P r t x y : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric R N p)
    (hx : Γ ⊢[PRAAx] split a b u N P r x)
    (hy : Γ ⊢[PRAAx] split a b u N P r y)
    (hz : Γ ⊢[PRAAx] dual R a z N p P x)
    (hv : Γ ⊢[PRAAx] dual R b v N p P y) :
    Γ ⊢[PRAAx] ZT.eq (numerator R a b N p t x y) (expanded b u z v N P r t x y) := by
  have right := ZB.dot_combination a b u (action R a) N y y y (actionArgs N p x) _ _ hy
  have move := ZB.dot_action R a b N p x y hs
  have left := ZB.combination_dot a b u (action R b) N x x x (actionArgs N p y) _ _ hx
  have az := ZB.multiple_dot (action R a) z u N (actionArgs N p x) x y _ hz
  have ub := ZB.dot_multiple (action R b) v u N (actionArgs N p y) y x _ hv
  have bb := ZB.dot_multiple (action R b) v b N (actionArgs N p y) y x _ hv
  ipra_zlc [numerator,expanded] right + 𝔞 P * az - 𝔞 r * move + 𝔞 r * left +
    𝔞 (r*P) * ub + (𝔞 r * 𝔞 r - 𝔞 r + 𝔞 t) * bb

#print axioms expansion

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
