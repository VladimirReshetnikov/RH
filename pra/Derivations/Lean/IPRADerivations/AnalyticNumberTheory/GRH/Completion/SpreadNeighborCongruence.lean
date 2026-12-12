import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRecovery

/-! Column tests for a split integral chart. The argument z of
the local coordinate readers can contain the class, original
integer matrix and column index. The argument x of the reverse
rows may vary with the oriented chart. Keeping these arguments
separate permits comparing the same integral column against two
reverse lattices. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCongruence

open_ipra
open SpreadNeighborRecord (record address subst_record subst_address transport)
open SpreadNeighborMatrix (transpose)
open SpreadNeighborPlaces (multiple subst_multiple)
open SpreadNeighborTest (detects)
open SpreadNeighborSplit (dual subst_dual vanishes)
open SpreadNeighborKernel (subst_annihilates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Split where
  matrix : PTm 2
  generator : PTm 2
  first : PTm 2
  second : PTm 2

def code (D : Split) (p i f x : PTm n) := record D.matrix D.generator p i f x

def place (D : Split) (p i l x z : PTm n) :=
  dual (transpose D.matrix) D.second D.first p i (address D.generator p i l x)
    (pairT l z) (pairT l z)

def accepts (D : Split) (p i f x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    place D (Syn.shift p) (Syn.shift i) (var 0) (Syn.shift x) (Syn.shift z))

ipra_subst code [subst_record]
ipra_subst place [subst_dual,subst_address]
ipra_subst accepts [Syn.subst_shift,Syn.shift_subst,subst_place]

theorem enlarge (v w u : PTm 2) (p i x y z a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (m : Γ ⊢[PRAAx] multiple w v p i y x a)
    (h : Γ ⊢[PRAAx] detects v u p i x z) : Γ ⊢[PRAAx] detects w u p i y z := by
  ipra_enter [r] with [hp,m] using [subst_multiple,subst_annihilates]
  exact h.allOpen.wk.impE (vanishes _ _ _ _ _ _ _ _ _ hp m r)

theorem carries (D : Split) (p i f l x y z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (same : Γ ⊢[PRAAx] code D p i f x ≐ code D p i f y) (hl : Γ ⊢[PRAAx] lt l f)
    (h : Γ ⊢[PRAAx] place D p i l x z) : Γ ⊢[PRAAx] place D p i l y z := by
  have a := transport D.matrix D.generator D.matrix D.generator p i f x y l hp same hl
  have b := transport D.matrix D.generator D.matrix D.generator p i f y x l hp same.eqSymm hl
  exact .andI (enlarge _ _ _ _ _ _ _ _ _ hp.andE₁ a h.andE₁)
    (vanishes _ _ _ _ _ _ _ _ _ hp.andE₁ b h.andE₂)

theorem transfer (D : Split) (p i f x y z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (same : Γ ⊢[PRAAx] code D p i f x ≐ code D p i f y)
    (h : Γ ⊢[PRAAx] accepts D p i f x z) : Γ ⊢[PRAAx] accepts D p i f y z := by
  ipra_enter [hl] with [hp,same] using [Fermat.subst_prime,subst_code,subst_place]
  exact carries D _ _ _ _ _ _ _ hp same hl (h.allOpen.wk.impE hl)

#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCongruence
