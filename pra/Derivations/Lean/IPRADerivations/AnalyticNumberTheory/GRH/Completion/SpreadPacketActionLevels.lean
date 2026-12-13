import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionCopies
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionRegular

/-! A two-prime packet uses two actual survivor enumerations and an arbitrary number of class orbits. The low group size is recomputed from the second residue chart, without a separate size assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadSingular (field survivors subst_survivors nonempty)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderReader (ρ : PTm 1) : PTm 1 :=
  let a := inst1 ρ (var 0)
  survivors (fstT a) (fstT (sndT a)) (sndT (sndT a))

theorem order_at (ρ : PTm 1) (p N s y : PTm n) (h : Γ ⊢[PRAAx] inst1 ρ y ≐ params p N s) :
    Γ ⊢[PRAAx] inst1 (orderReader ρ) y ≐ survivors p N s := by
  change Γ ⊢[PRAAx] Syn.subst ![y] (orderReader ρ) ≐ _
  simp only [orderReader,subst_survivors,subst_inst1,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [h] using [subst_survivors]
  ipra_eval [params,subst_survivors]

def pairShift (ρ σ : PTm 1) := joint (shiftClass ρ) (shiftClass σ) (orderReader σ) (orderReader σ)
def pairDiff (ρ σ : PTm 1) := joint (difference ρ) (difference σ) (orderReader σ) (orderReader σ)
def pairRecover (ρ σ : PTm 1) :=
  joint (recoverLabel ρ) (recoverLabel σ) (orderReader σ) (orderReader σ)

structure Levels (n : ℕ) where
  p : PTm n
  N : PTm n
  s : PTm n
  q : PTm n
  M : PTm n
  t : PTm n
  count : PTm n

namespace Levels

variable (L : Levels n)

def first := params L.p L.N L.s
def second := params L.q L.M L.t
def order := survivors L.p L.N L.s * survivors L.q L.M L.t
def classes := L.count*L.order
def valid := field L.p L.N ⋏ field L.q L.M ⋏ le one L.count

theorem positive (f : Γ ⊢[PRAAx] L.valid) : Γ ⊢[PRAAx] le one L.order :=
  Common.one_le_mul _ _ (nonempty _ _ _ f.andE₁) (nonempty _ _ _ f.andE₂.andE₁)

theorem pair_laws (ρ σ : PTm 1) (y : PTm n)
    (a : Γ ⊢[PRAAx] inst1 ρ y ≐ L.first)
    (b : Γ ⊢[PRAAx] inst1 σ y ≐ L.second)
    (f : Γ ⊢[PRAAx] L.valid) :
    Γ ⊢[PRAAx] laws (pairShift ρ σ) (pairDiff ρ σ) (pairRecover ρ σ) L.order L.order y := by
  have e := order_at σ L.q L.M L.t y b
  have w := nonempty _ _ L.t f.andE₂.andE₁
  exact product _ _ _ _ _ _ _ _ _ _ _ _ _ e e w w
    (regular ρ L.p L.N L.s y a f.andE₁) (regular σ L.q L.M L.t y b f.andE₂.andE₁)

theorem two_level (ρ σ τ : PTm 1) (y : PTm n)
    (a : Γ ⊢[PRAAx] inst1 ρ y ≐ L.first)
    (b : Γ ⊢[PRAAx] inst1 σ y ≐ L.second)
    (c : Γ ⊢[PRAAx] inst1 τ y ≐ L.count)
    (f : Γ ⊢[PRAAx] L.valid) :
    Γ ⊢[PRAAx] laws (copies (pairShift ρ σ) τ) (pairDiff ρ σ) (pairRecover ρ σ)
      (succ (pred L.order)) L.classes y := by
  ipra_rw [(Common.pos_of_one_le (L.positive f)).eqSymm] using [subst_laws]
  exact copies_laws _ _ _ _ _ _ _ _ c f.andE₂.andE₂ (L.pair_laws ρ σ y a b f)

#print axioms order_at
#print axioms positive
#print axioms pair_laws
#print axioms two_level

end Levels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
