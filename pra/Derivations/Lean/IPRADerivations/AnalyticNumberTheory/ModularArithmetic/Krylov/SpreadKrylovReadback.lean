import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovForced

/-! Equal short records give the same observed orbit columns.
The folded triangle gives the low chain entries and the extra
panel gives the late complementary entries. Use propagation
through the flag for everything else. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fitted (Y : PTm 3) (b h d : PTm 2) (p N L r x : PTm n) :=
  frame Y b h d p N L x ⋏ extraLevels h N L r x

ipra_subst fitted

theorem fitted_level (Y : PTm 3) (b h d : PTm 2) (p N L r x i : PTm n)
    (f : Γ ⊢[PRAAx] fitted Y b h d p N L r x) (hi : Γ ⊢[PRAAx] le i L) :
    Γ ⊢[PRAAx] inst2 h i x ≐ i :=
  level_at _ _ _ _ _ _ _ _ f.andE₁.andE₁ f.andE₁.andE₂.andE₁ hi

theorem fitted_lead (Y : PTm 3) (b h d : PTm 2) (p N L r x j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (f : Γ ⊢[PRAAx] fitted Y b h d p N L r x) (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] leading b h d p N x j := by
  have data := f.andE₁
  unfold frame at data
  ipra_rcases data as ⟨a,_,b₀,c,_⟩
  exact travel _ _ _ _ _ _ _ _ _ hp hn a b₀ c hj

theorem orbit_readback (U Y : PTm 3) (b h d : PTm 2) (p r k x y i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (succ (r+r)+k))
    (hj : Γ ⊢[PRAAx] le j (r+r))
    (f : Γ ⊢[PRAAx] fitted Y b h d p (succ (r+r)+k) (r+r) r x)
    (g : Γ ⊢[PRAAx] fitted Y b h d p (succ (r+r)+k) (r+r) r y)
    (d₀ : Γ ⊢[PRAAx] equalMod d p (r+r) x y)
    (e : Γ ⊢[PRAAx] record U b p r k x ≐ record U b p r k y) :
    Γ ⊢[PRAAx] rem (inst2 b i (pairT j x)) p ≐ rem (inst2 b i (pairT j y)) p := by
  have both := unpack _ _ _ _ _ _ _ hp e
  have hn := le_add_right (Γ := Γ) (succ (r+r)) k
  have a := fitted_lead _ _ _ _ _ _ _ _ _ _ hp hn f hj
  have c := fitted_lead _ _ _ _ _ _ _ _ _ _ hp hn g hj
  ipra_cases (lt_or_le (r+r) i) as [late,chain] with [hp,hi,hj,f,g,a,c,d₀,both]
  · ipra_cases (lt_or_le r j) as [high,low] with [hp,hi,hj,f,g,a,c,d₀,both,late]
    · exact extra_orbit _ _ _ _ _ _ _ _ _ hp late hi hj high both.andE₁
    · exact forced _ _ _ _ _ _ _ _ _ _ hp hi hj a c
        (le_congr (.eqRefl _) (extra_level _ _ _ _ _ _ f.andE₂ hi late).eqSymm low)
        (le_congr (.eqRefl _) (extra_level _ _ _ _ _ _ g.andE₂ hi late).eqSymm low) d₀
  · ipra_cases (lt_or_le i j) as [early,high] with [hp,hi,hj,f,g,a,c,d₀,both,chain]
    · exact triangle_at _ _ _ _ _ _ _ hp early hj both.andE₂
    · exact forced _ _ _ _ _ _ _ _ _ _ hp hi hj a c
        (le_congr (.eqRefl _) (fitted_level _ _ _ _ _ _ _ _ _ _ f chain).eqSymm high)
        (le_congr (.eqRefl _) (fitted_level _ _ _ _ _ _ _ _ _ _ g chain).eqSymm high) d₀

#print axioms orbit_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
