import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtTwist
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics

/-!
# A term for the inverse CRT coordinates

The CRT transport of finite sums uses an index with digits `x mod m` and
`x mod N`. This module supplies the term that recovers `x` from those two
digits below the product of coprime moduli. The term is needed to transport
an arbitrary input vector under the two coordinate-wise character operators.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CrtResidueDecode

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (res res_lt res_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev numerator (N a b : PTm n) := b + monus N (rem a N)

/-- The representative reconstructed from the residues `a` modulo `m` and `b` modulo `N`. -/
def decode (m N a b : PTm n) : PTm n := res m N (numerator N a b) * m + a

@[simp] theorem subst_decode {k : ℕ} (σ : Fin n → PTm k) (m N a b : PTm n) :
    Syn.subst σ (decode m N a b) = decode (Syn.subst σ m) (Syn.subst σ N) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [decode, numerator, res, PowerResidue.inv, PowerResidue.bC, PowerResidue.bS, PowerResidue.bT,
    gcd, subst_ex2, subst_eqb, subst_ap2, Bezout.subst_cur, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    PTm.subst_pred, one, PTm.subst_zero, PTm.subst_succ, rem]

/-- The literal decoder is bounded by the modulus product and has the specified two residues. -/
theorem decode_coordinates (m N a b : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hN : Γ ⊢[PRAAx] le two N) (coprime : Γ ⊢[PRAAx] gcd m N ≐ one)
    (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] lt (decode m N a b) (m*N) ⋏
      ((rem (decode m N a b) m ≐ a) ⋏ (rem (decode m N a b) N ≐ b)) := by
  let k := res m N (numerator N a b)
  have posN : Γ ⊢[PRAAx] N ≐ succ (pred N) := by ipra_pos [hN]
  have hk : Γ ⊢[PRAAx] lt k N := res_lt hN
  have range := lt_congr (.eqRefl (k*m+a)) (mul_comm N m) (LeanProofs.IPRA.Order.mul_add_lt_mul hk ha)
  have left := (BlockSum.qr_block (i := k) hm ha).andE₂
  have represented : Γ ⊢[PRAAx] rem (decode m N a b) N ≐ rem (a+m*k) N :=
    congrAp2 remF (by unfold decode; ipra_ring) (.eqRefl N)
  have replace := rem_add_congr posN (.eqRefl (rem a N)) (res_spec (b := numerator N a b) hN coprime)
  have reduceA := rem_add_congr posN (Division.rem_idempotent (x := a) posN).eqSymm
    (.eqRefl (rem (numerator N a b) N))
  have fill := eq_add_of_le (le_of_lt (AnalyticNumberTheory.Multiplicative.rem_lt' posN a))
  have offset : Γ ⊢[PRAAx] rem a N + numerator N a b ≐ b + N*one := by
    dsimp only [numerator]
    ipra_lc -natEq fill
  have right := represented.eqTrans (replace.eqTrans (reduceA.eqTrans
    ((congrAp2 remF offset (.eqRefl N)).eqTrans ((rem_add_mul' posN).eqTrans
      (AnalyticNumberTheory.CrtBijection.rem_small posN hb)))))
  exact .andI range (.andI left right)

/-- Decoding the two residues of a number below the product recovers that number. -/
theorem decode_residues (m N x : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hN : Γ ⊢[PRAAx] le two N) (coprime : Γ ⊢[PRAAx] gcd m N ≐ one)
    (hx : Γ ⊢[PRAAx] lt x (m*N)) :
    Γ ⊢[PRAAx] decode m N (rem x m) (rem x N) ≐ x := by
  have posN : Γ ⊢[PRAAx] N ≐ succ (pred N) := by ipra_pos [hN]
  have bounds := AnalyticNumberTheory.CrtBijection.crt_into hm posN x
  have checked := decode_coordinates m N (rem x m) (rem x N) hm hN coprime bounds.andE₁ bounds.andE₂
  exact AnalyticNumberTheory.CrtBijection.crt_inj hm posN coprime checked.andE₁ hx
    checked.andE₂.andE₁ checked.andE₂.andE₂

/-- Repack the flat CRT transport index by applying the explicit representative decoder to its digits. -/
def decodeIndex (m N i : PTm n) : PTm n := decode m N (rem i m) (quo i m)

/-- The flat transport used in `CrtTwist.crt_transport` followed by the decoder is the original index. -/
theorem decode_transport (m N x : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hN : Γ ⊢[PRAAx] le two N) (coprime : Γ ⊢[PRAAx] gcd m N ≐ one)
    (hx : Γ ⊢[PRAAx] lt x (m*N)) :
    Γ ⊢[PRAAx] decodeIndex m N (rem x m+m*rem x N) ≐ x := by
  have digits := crt_sig_rq hm x N
  have read : Γ ⊢[PRAAx] decodeIndex m N (rem x m+m*rem x N) ≐ decode m N (rem x m) (rem x N) := by
    unfold decodeIndex decode
    have atA := (congrAp2 remF digits.andE₁ (.eqRefl N))
    have fuel := congrAdd digits.andE₂ (congrMonus (.eqRefl N) atA)
    have inverse := congrAp2 remF (congrMul (.eqRefl (PowerResidue.inv m N)) fuel) (.eqRefl N)
    exact congrAdd (congrMul inverse (.eqRefl m)) digits.andE₁
  exact read.eqTrans (decode_residues m N x hm hN coprime hx)

/-- The value of an arbitrary body on the grid, with outer coordinate `b` and inner coordinate `a`. -/
def decodedBody (f : PTm 2) : PTm 3 :=
  inst2 f (decode (fstT (fstT (var 2))) (sndT (fstT (var 2))) (var 1) (var 0)) (sndT (var 2))

theorem decoded_body_at (f : PTm 2) (m N a b x : PTm n) :
    Γ ⊢[PRAAx] inst3 (decodedBody f) b a (pairT (pairT m N) x) ≐ inst2 f (decode m N a b) x := by
  change Γ ⊢[PRAAx] Syn.subst ![b, a, pairT (pairT m N) x] (decodedBody f) ≐ _
  simp only [decodedBody, subst_inst2, subst_decode, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine congrInst2 f ?_ (snd_pair _ _)
  ipra_congr (decode (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [ct_ff m N x, ct_sf m N x, .eqRefl a, .eqRefl b] using [subst_decode]

/-- A sum over the original period equals the sum over the rectangular CRT coordinates. -/
theorem sum_decoded_grid (f : PTm 2) (m N x : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hN : Γ ⊢[PRAAx] le two N) (coprime : Γ ⊢[PRAAx] gcd m N ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF f) (m*N) x ≐
      ap2 (sumF (oB (decodedBody f))) N (pairT m (pairT (pairT m N) x)) := by
  let core := pairT (pairT m N) x
  let data := pairT m core
  let flat := BlockSum.flatB (decodedBody f)
  have posN : Γ ⊢[PRAAx] N ≐ succ (pred N) := by ipra_pos [hN]
  have changeIndex : Γ ⊢[PRAAx] ap2 (sumF f) (m*N) x ≐
      ap2 (sumF (crtB flat)) (m*N) (pairT (pairT m N) data) := by
    refine sum_congr_bounded f (crtB flat) x (pairT (pairT m N) data) (m*N) ?_
    ipra_enter [hi] with [hm, hN] using [data, core]
    let M := Syn.shift m
    let Q := Syn.shift N
    let X := Syn.shift x
    let i : PTm (n+1) := var 0
    let j := rem i M + M*rem i Q
    have unit := (AnalyticNumberTheory.Euler.shift_cop coprime).wk (ψ := lt i (M*Q))
    have read := decode_transport M Q i hm hN unit hi
    exact ((crtB_at flat i M Q (pairT M (pairT (pairT M Q) X))).eqTrans
      ((BlockSum.flat_at (decodedBody f) j M (pairT (pairT M Q) X)).eqTrans
        ((decoded_body_at f M Q (rem j M) (quo j M) X).eqTrans
          (congrInst2 f read (.eqRefl X))))).eqSymm
  refine changeIndex.eqTrans ((crt_transport hm posN coprime flat data).eqTrans ?_)
  exact (congrAp2 (sumF flat) (mul_comm m N) (.eqRefl data)).eqTrans (BlockSum.flatten (decodedBody f) hm)

#print axioms decode_coordinates
#print axioms decode_residues
#print axioms decode_transport
#print axioms sum_decoded_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CrtResidueDecode
