import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborProfile
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! Unit normalization of a reverse functional over Z/p², or of
its divided row over F_p. Choosing the last unit zeroes the low
digits beyond the pivot. The original entry at the pivot need
not be a reduced representative. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalize

open_ipra
open SpreadNeighborDigits (shape)
open PowerResidue (inv res res_spec res_unique)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one coprime_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pivot (v : PTm 2) (p i j x : PTm n) :=
  le j i ⋏ neg (rem (inst2 v j x) p ≐ zero) ⋏ Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
    lt (Syn.shift j) (var 0) ⟶ rem (inst2 v (var 0) (Syn.shift x)) (Syn.shift p) ≐ zero)

def inverse (d B : PTm n) := inv d B

def data (v : PTm 2) (B j x : PTm n) := pairT (inverse (inst2 v j x) B) (pairT B x)

def norm (v : PTm 2) : PTm 2 :=
  rem (fstT (var 1)*inst2 v (var 0) (sndT (sndT (var 1)))) (fstT (sndT (var 1)))

ipra_subst pivot [Syn.subst_shift,Syn.shift_subst]

theorem subst_inverse {m : ℕ} (σ : Fin n → PTm m) (d B : PTm n) :
    Syn.subst σ (inverse d B) = inverse (Syn.subst σ d) (Syn.subst σ B) := by
  simp only [inverse,inv,PowerResidue.bC,PowerResidue.bS,PowerResidue.bT,PTm.subst_add,
    PTm.subst_mul,PTm.subst_monus,PTm.subst_pred,subst_eqb,gcd,subst_ex2,Bezout.subst_cur,
    PTm.subst_succ,PTm.subst_zero]

ipra_subst data [subst_inverse]

theorem norm_at (v : PTm 2) (B j x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (norm v) t (data v B j x) ≐ res (inst2 v j x) B (inst2 v t x) := by
  ipra_eval [norm,data]
  exact congrAp2 remF (congrMul (.eqRefl _) (congrInst2 v (.eqRefl _)
    ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))) (.eqRefl _)

theorem two_square {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le two (p*p) := by
  ipra_le! with [hp]

theorem unit_pivot {p d : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hit : Γ ⊢[PRAAx] neg (rem d p ≐ zero)) :
    Γ ⊢[PRAAx] (gcd d p ≐ one) ⋏ (gcd d (p*p) ≐ one) := by
  ipra_rcases zero_or_succ d as bad | pos with [hp,hit]
  · exact .botE _ (hit.impE ((congrAp2 remF bad (.eqRefl p)).eqTrans (rem_zero _)))
  have cop := gcd_comm_one pos (gcd_prime hp hit)
  exact .andI cop (coprime_mul pos cop cop)

theorem trailing {p B c a b : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hB : Γ ⊢[PRAAx] le two B) (factor : Γ ⊢[PRAAx] B ≐ p*c)
    (vanish : Γ ⊢[PRAAx] rem b p ≐ zero) :
    Γ ⊢[PRAAx] rem (res a B b) p ≐ zero := by
  refine (Division.rem_rem_of_mul (Common.pos_of_two_le hp) (Common.pos_of_two_le hB)
    factor).eqTrans ?_
  refine (Euler.rem_mul_rem hp (inv a B) b).eqSymm.eqTrans ?_
  ipra_rw [vanish,mul_zero,rem_zero]

theorem normalized (v : PTm 2) (p B c i j x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hB : Γ ⊢[PRAAx] le two B) (factor : Γ ⊢[PRAAx] B ≐ p*c)
    (h : Γ ⊢[PRAAx] pivot v p i j x) (unit : Γ ⊢[PRAAx] gcd (inst2 v j x) B ≐ one) :
    Γ ⊢[PRAAx] shape (norm v) p B i j (data v B j x) := by
  refine .andI h.andE₁ (.andI ?_ ?_)
  · exact (norm_at _ _ _ _ _).eqTrans (res_unique hB unit hB
      (congrAp2 remF (by ipra_ring) (.eqRefl _))).eqSymm
  have tail := h.andE₂.andE₂
  ipra_enter [ht] with [hp,hB,factor] using [subst_data]
  ipra_rw [norm_at]
  exact .andI (PowerResidue.res_lt hB)
    (.impI (trailing hp.wk hB.wk factor.wk ((tail.allOpen.wk.wk.impE ht.wk).impE Prf.hyp0)))

theorem field (v : PTm 2) (p i j x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] pivot v p i j x) :
    Γ ⊢[PRAAx] shape (norm v) p p i j (data v p j x) :=
  normalized v p p one i j x hp.andE₁ hp.andE₁ (by ipra_ring) h
    (unit_pivot hp h.andE₂.andE₁).andE₁

theorem square (v : PTm 2) (p i j x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] pivot v p i j x) :
    Γ ⊢[PRAAx] shape (norm v) p (p*p) i j (data v (p*p) j x) :=
  normalized v p (p*p) p i j x hp.andE₁ (two_square hp.andE₁) (.eqRefl _) h
    (unit_pivot hp h.andE₂.andE₁).andE₂

#print axioms field
#print axioms square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalize
