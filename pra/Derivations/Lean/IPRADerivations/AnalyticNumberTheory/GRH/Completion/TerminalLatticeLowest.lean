import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeTail

/-! Pay all signed coefficient prices from just the lowest
conjugate valuation of one fixed element. The bound concerns
the product after all local corrections have been combined. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open PolynomialBisection (zle_scale_cancel)
open Products (fact)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open TerminalNewtonEnvelope (estimates ordinate tail point subst_estimates)
open TerminalNewtonPrefix (sorted subst_sorted subst_val subst_sum subst_zle)
open TerminalNewtonFactors (Table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowest (V : ZB) (L m y a b : PTm n) :=
  zle (ZT.ofNat (fact L)*(⟨b,a⟩ : ZT n)) (V.val (pred m) y)

private theorem subst_signed_pair {k : ℕ} (σ : Fin n → PTm k) (a b : PTm n) :
    ZT.subst σ (⟨a,b⟩ : ZT n) = ⟨Syn.subst σ a,Syn.subst σ b⟩ := rfl

ipra_subst lowest [subst_zle,subst_val,fact,subst_signed_pair]

theorem coefficient_floor (V : ZB) (P p L m y a b j : PTm n)
    (e : Γ ⊢[PRAAx] estimates V P p L m y)
    (bound : Γ ⊢[PRAAx] lowest V L m y a b)
    (hj : Γ ⊢[PRAAx] lt j m) (nz : Γ ⊢[PRAAx] nonzero (entry P j)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (value p (entry P j) + ZT.ofNat (monus m j)*(⟨a,b⟩ : ZT n)) := by
  have pay := (point V P p L m y j e (le_of_lt hj)).andE₁.impE nz
  have t := tail_minimum V m y j m e.andE₁ (le_of_lt hj) (le_refl _)
  unfold lowest at bound
  have hf : Γ ⊢[PRAAx] le one (fact L) := OrderTactics.factF_one_le _ _
  apply zle_scale_cancel hf
  unfold ordinate tail at pay
  change Γ ⊢[PRAAx] zle (ZT.ofNat (fact L)* -(⟨a,b⟩ : ZT n)) (V.val (pred m) y) at bound
  ipra_zle zsl pay + zsl t + 𝔞 (monus m j)*zsl bound

theorem of_lowest (V : ZB) (P p L m y a b : PTm n)
    (e : Γ ⊢[PRAAx] estimates V P p L m y)
    (bound : Γ ⊢[PRAAx] lowest V L m y a b) :
    Γ ⊢[PRAAx] test p a b P m := by
  apply (criterion _ _ _ _ _).iffMp
  unfold TerminalIndexedHomogeneous.prices TerminalIndexedValuation.pays
  ipra_enter [hj,nz] with [e,bound] using [subst_estimates,subst_lowest,subst_entry,
    subst_nonzero,subst_zle,subst_value]
  exact coefficient_floor V _ _ _ _ _ _ _ _ e bound hj nz

theorem of_lowest_factor (R : Table) (V : ZB) (P p L m y a b : PTm n)
    (d : Γ ⊢[PRAAx] R.data V m y) (h : Γ ⊢[PRAAx] R.aligned P p L m y)
    (bound : Γ ⊢[PRAAx] lowest V L m y a b) :
    Γ ⊢[PRAAx] test p a b P m :=
  of_lowest V P p L m y a b (R.envelope V P p L m y d h) bound

#print axioms coefficient_floor
#print axioms of_lowest
#print axioms of_lowest_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSlope
