import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPositivePreimage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNegativePreimage

/-! A primitive row separates the last unknown coordinate. The
dot products can be compared by exchanging just the two summands
at that coordinate. This completes the positive preimage, and
hence both local image tests from reverse membership. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborColumnImage

open_ipra
open SpreadNeighborBasisChange (negative size inverse)
open SpreadNeighborBasisProgram (assembled)
open SpreadNeighborPositivePreimage (recovered vector other pairing)
open SpreadNeighborGenerator (position)
open SpreadNeighborMatrix (transpose)
open SpreadNeighborKernel (body body_at dot annihilates)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborPlaces (multiple)
open SpreadNeighborRebase (input subst_input)
open SpreadNeighborBasisProducts (split maps)
open SpreadNeighborLocalMap (hits)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k N i p x y z t : PTm n}

def exchange (f g : PTm 2) : PTm 2 :=
  let d := sndT (var 1)
  inst2 f (var 0) (fstT d) + eqb (fstT (var 1)) (var 0)*inst2 g (var 0) (sndT d)

theorem exchange_at (f g : PTm 2) (k x y t : PTm n) :
    Γ ⊢[PRAAx] inst2 (exchange f g) t (pairT k (pairT x y)) ≐
      inst2 f t x + eqb k t * inst2 g t y := by
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT k (pairT x y)] (exchange f g) ≐ _
  simp only [exchange,subst_inst2,subst_eqb,subst_fstT,subst_sndT,PTm.subst_mul,PTm.subst_add,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair]

theorem exchange_sum (f g : PTm 2) (x y : PTm n) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x + inst2 g k y ≐
      ap2 (sumF (exchange f g)) N (pairT k (pairT x y)) := by
  refine (congrAdd (.eqRefl _) (sum_delta g hk).eqSymm).eqTrans ?_
  ipra_sum_lin on N [ht]
  rw [inst2_dB]
  ipra_rw [exchange_at,fst_pair,snd_pair]

theorem cancel (a b : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (pred q*a+(a+b)) q ≐ rem b q := by
  have pos := Common.pos_of_two_le hq
  refine (congrAp2 remF (show Γ ⊢[PRAAx] pred q*a+(a+b) ≐ b+q*a from ?_) (.eqRefl _)).eqTrans
    (rem_add_mul' pos)
  ipra_rw [pos,pred_succ]
  ipra_ring

private theorem swapped {a b : PTm n}
    (u : Γ ⊢[PRAAx] neg (t ≐ k) ⟶ rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] rem (b + eqb k t*a) q ≐ rem (a + eqb k t*b) q := by
  ipra_rcases eq_or_ne t k as hit | miss with [u]
  · ipra_rw [eqb_of_eq hit.eqSymm,one_mul,one_mul,add_comm]
  · have no : _ ⊢[PRAAx] neg (k ≐ t) := .impI (miss.wk.impE Prf.hyp0.eqSymm)
    ipra_rw [eqb_of_ne no,zero_mul,zero_mul,add_zero,add_zero]
    exact (u.impE miss).eqSymm

theorem last (f g : PTm 2) (x y : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hk : Γ ⊢[PRAAx] lt k N)
    (e : Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) q ≐ rem (ap2 (sumF g) N y) q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift q) ≐
      rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (inst2 f k x) q ≐ rem (inst2 g k y) q := by
  let s := ap2 (sumF f) N x
  have pos := Common.pos_of_two_le hq
  refine (cancel s _ hq).eqSymm.eqTrans (.eqTrans ?_ (cancel s _ hq))
  refine rem_add_congr pos (.eqRefl _) ((rem_add_congr pos e (.eqRefl _)).eqTrans ?_)
  ipra_rw [exchange_sum g f y x hk]
  unfold s
  ipra_rw [exchange_sum f g x y hk]
  refine rem_sum_congr _ _ _ _ _ pos ?_
  ipra_enter [ht] with [hq]
  ipra_rw [exchange_at,exchange_at]
  exact swapped (h.allOpen.wk.impE ht)

theorem unit_cancel (b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd b q ≐ one)
    (h : Γ ⊢[PRAAx] rem (b*x) q ≐ rem (b*y) q) :
    Γ ⊢[PRAAx] rem x q ≐ rem y q := by
  refine (PowerResidue.mul_inv_rem hq hu x).eqSymm.eqTrans
    (.eqTrans ?_ (PowerResidue.mul_inv_rem hq hu y))
  ipra_rw [mul_comm b (PowerResidue.inv b q),mul_assoc,mul_assoc]
  exact rem_mul_congr (Common.pos_of_two_le hq) (.eqRefl _) h

theorem complete (r a b : PTm 2) (hq : Γ ⊢[PRAAx] le two q)
    (hk : Γ ⊢[PRAAx] lt k (succ i)) (hu : Γ ⊢[PRAAx] gcd (inst2 r k z) q ≐ one)
    (e : Γ ⊢[PRAAx] rem (dot r a i z x) q ≐ rem (dot r b i z y) q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
      rem (inst2 a (var 0) (Syn.shift x)) (Syn.shift q) ≐
      rem (inst2 b (var 0) (Syn.shift y)) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (inst2 a k x) q ≐ rem (inst2 b k y) q := by
  apply unit_cancel _ hq hu
  ipra_rw [(body_at r a k z x).eqSymm,(body_at r b k z y).eqSymm]
  refine last _ _ _ _ hq hk e ?_
  ipra_enter [ht,off] with [hq]
  ipra_rw [body_at,body_at]
  exact rem_mul_congr (Common.pos_of_two_le hq) (.eqRefl _) ((h.allOpen.wk.wk.impE ht).impE off)

theorem fill (r a b : PTm 2) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] lt k (succ i)) (hu : Γ ⊢[PRAAx] gcd (inst2 r k z) (p*p) ≐ one)
    (e : Γ ⊢[PRAAx] rem (dot r a i z x) (p*p) ≐ rem (dot r b i z y) (p*p))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
      rem (inst2 a (var 0) (Syn.shift x)) (Syn.shift p*Syn.shift p) ≐
      rem (inst2 b (var 0) (Syn.shift y)) (Syn.shift p*Syn.shift p))) :
    Γ ⊢[PRAAx] multiple a b p i x y one := by
  have atK := complete r a b (two_square hp) hk hu e
    (by simpa only [Syn.shift,PTm.subst_mul] using h)
  ipra_enter [ht] with [atK]
  have d := h.allOpen.wk.impE ht
  ipra_rw [one_mul]
  ipra_rcases eq_or_ne (var 0) (Syn.shift k) as hit | miss with [d,atK]
  · ipra_rw [hit]
    exact atK.eqSymm
  · exact (d.impE miss).eqSymm

theorem lift (v r u : PTm 2) (P I K : PTm 1) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] inst1 P z ≐ p) (b : Γ ⊢[PRAAx] inst1 I z ≐ i)
    (hk : Γ ⊢[PRAAx] lt (inst1 K z) (succ i))
    (hu : Γ ⊢[PRAAx] gcd (inst2 r (inst1 K z) z) (p*p) ≐ one)
    (g : Γ ⊢[PRAAx] inverse (assembled v r P I K) p i z)
    (m : Γ ⊢[PRAAx] annihilates (transpose (negative (assembled v r P I K))) u p i
      (pairT (position v p i z) z) y) :
    Γ ⊢[PRAAx] multiple (recovered (assembled v r P I K) K u) u p i (input i z (pairT z y)) y one := by
  refine fill r _ _ hp hk hu (pairing (assembled v r P I K) K u hp (.andI a b) g m) ?_
  ipra_enter [ht,off] with [a,b,hp,hk] using [subst_input,subst_inst1]
  exact other v r u P I K _ hp a b hk ht off

theorem column (v r u w : PTm 2) (P I K : PTm 1) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] inst1 P z ≐ p) (b : Γ ⊢[PRAAx] inst1 I z ≐ i)
    (hk : Γ ⊢[PRAAx] lt (inst1 K z) (succ i))
    (hu : Γ ⊢[PRAAx] gcd (inst2 r (inst1 K z) z) (p*p) ≐ one)
    (m : Γ ⊢[PRAAx] SpreadNeighborSplit.dual (transpose (negative (assembled v r P I K)))
      w u p i (pairT (position v p i z) z) y y) :
    let H := assembled v r P I K
    Γ ⊢[PRAAx] hits (split H u w) (maps H (vector H K u) (SpreadNeighborNegativePreimage.vector H w))
      p i z y :=
  .andI (lift v r u P I K hp.andE₁ a b hk hu
    (SpreadNeighborBasisProgram.checked v r K hp.andE₁ a b (.eqRefl _) hk hu) m.andE₂)
    (SpreadNeighborNegativePreimage.lift (assembled v r P I K) w _ _ _ _ hp (.andI a b) m.andE₁)

open SpreadNeighborBasisProgram (prepared source source_at)
open SpreadNeighborCodeExt (decoded repack localBasis)
open SpreadNeighborBasisChange (Basis)

theorem at_place (B : Basis) (u w : PTm 2) (P I : PTm 1) (l d s : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] inst1 P (pairT l (pairT d x)) ≐ p)
    (b : Γ ⊢[PRAAx] inst1 I (pairT l (pairT d x)) ≐ i)
    (a' : Γ ⊢[PRAAx] inst1 P (pairT l (pairT (repack d) x)) ≐ p)
    (b' : Γ ⊢[PRAAx] inst1 I (pairT l (pairT (repack d) x)) ≐ i) :
    let H := localBasis (prepared B P I)
    let K := source B.row P I
    let D := split H u w
    (Γ ⊢[PRAAx] SpreadNeighborCongruence.place D p i l (pairT d x) s) →
    (Γ ⊢[PRAAx] hits D (maps H (vector H K u) (SpreadNeighborNegativePreimage.vector H w))
      p i (pairT l (pairT d x)) (pairT l s)) := by
  intro H K D m
  let r := decoded (SpreadNeighborLocalUnit.row B.row P I)
  let x₀ := pairT l (pairT d x)
  have e := source_at B.row a b
  have hk : Γ ⊢[PRAAx] lt (inst1 K x₀) (succ i) :=
    lt_congr e.eqSymm (.eqRefl _) (SpreadNeighborLocalUnit.inside B.row p i x₀)
  have hu : Γ ⊢[PRAAx] gcd (inst2 r (inst1 K x₀) x₀) (p*p) ≐ one := by
    unfold K x₀
    ipra_rw [e] using [SpreadNeighborIdeal.subst_gcd]
    exact SpreadNeighborLocalUnit.unit B.row P I _ _ _ _ _ hp a' b'
  exact column (decoded B.mark) r u w P I K hp a b hk hu m

#print axioms at_place

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborColumnImage
