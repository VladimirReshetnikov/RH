import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePrimeOriginal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonReadback

/-! The effective index t need only bound the largest conjugate
valuation of the original determinant. Compare each nonzero
coefficient with the constant coefficient, then reverse the order. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open PolynomialBisection (zle_scale_cancel)
open Products (fact)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open TerminalNewtonEnvelope (estimates ordinate tail point subst_estimates)
open TerminalNewtonPrefix (block subst_val subst_zle)
open TerminalNewtonFactors (Table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def highest (V : ZB) (L y t : PTm n) := zle (V.val zero y) (ZT.ofNat (fact L)*ZT.ofNat t)

def reversal (P C p m j : PTm n) :=
  nonzero (entry C j) ⟶ nonzero (entry P (monus m j)) ⋏
    ZT.eq (value p (entry C j)+value p (entry P zero)) (value p (entry P (monus m j)))

def reversed (P C p m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  reversal (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift m) (var 0))

ipra_subst highest [subst_zle,subst_val,fact]
ipra_subst reversal [subst_nonzero,subst_entry,ZT.subst_eq,subst_value]
ipra_subst reversed [Syn.subst_shift,Syn.shift_subst,subst_reversal]

theorem before_inversion (V : ZB) (P p L m y t k : PTm n)
    (e : Γ ⊢[PRAAx] estimates V P p L m y) (b : Γ ⊢[PRAAx] highest V L y t)
    (hk : Γ ⊢[PRAAx] le k m) (nz : Γ ⊢[PRAAx] nonzero (entry P k)) :
    Γ ⊢[PRAAx] zle (value p (entry P zero)) (value p (entry P k)+ZT.ofNat k*ZT.ofNat t) := by
  have a := (point V P p L m y k e hk).andE₁.impE nz
  have h := block V m y zero k e.andE₁ (zero_le _) hk
  ipra_rw [monus_zero k] at h using [subst_zle]
  change Γ ⊢[PRAAx] zle (V.sum k y - V.sum zero y) (ZT.ofNat k*V.val zero y) at h
  have hf : Γ ⊢[PRAAx] le one (fact L) := OrderTactics.factF_one_le _ _
  apply zle_scale_cancel hf
  unfold highest at b
  ipra_zle [ordinate,tail] zsl a + zsl h + 𝔞 k*zsl b with -ZT.toZ_eq e.andE₂.andE₁.andE₂

private theorem paid (A B C : ZT n) (k t : PTm n)
    (a : Γ ⊢[PRAAx] zle B (C + ZT.ofNat k*ZT.ofNat t))
    (e : Γ ⊢[PRAAx] ZT.eq (A+B) C) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (A + ZT.ofNat k*ZT.ofNat t) := by
  ipra_zle zsl a with ZT.toZ_eq e

theorem of_highest (V : ZB) (P C p L m y t : PTm n)
    (e : Γ ⊢[PRAAx] estimates V P p L m y) (b : Γ ⊢[PRAAx] highest V L y t)
    (r : Γ ⊢[PRAAx] reversed P C p m) :
    Γ ⊢[PRAAx] test p t zero C m := by
  apply (criterion _ _ _ _ _).iffMp
  unfold TerminalIndexedHomogeneous.prices TerminalIndexedValuation.pays
  ipra_enter [hj] with [e,b,r] using [subst_estimates,subst_highest,subst_reversed,subst_entry,
    subst_nonzero,subst_zle,subst_value]
  ipra_scope j sh Δ shifting [P,C,p,L,m,y,t]
  ipra_specialize r at j as h with [hj] using [reversed,subst_reversal]
  ipra_enter [hn] with [e,b,h]
  have s := h.impE hn
  have a := before_inversion V P' p' L' m' y' t' (monus m' j) e b (Common.monus_le_self _ _) s.andE₁
  exact paid (value p' (entry C' j)) _ _ _ _ a s.andE₂

theorem of_factors (R : Table) (V : ZB) (P C p L m y t : PTm n)
    (d : Γ ⊢[PRAAx] R.data V m y) (h : Γ ⊢[PRAAx] R.aligned P p L m y)
    (b : Γ ⊢[PRAAx] highest V L y t) (r : Γ ⊢[PRAAx] reversed P C p m) :
    Γ ⊢[PRAAx] test p t zero C m :=
  of_highest V P C p L m y t (R.envelope V P p L m y d h) b r

#print axioms before_inversion
#print axioms of_highest
#print axioms of_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSlope
