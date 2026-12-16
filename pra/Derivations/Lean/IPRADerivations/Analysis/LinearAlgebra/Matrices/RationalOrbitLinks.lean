import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkMoments

/-! # Link estimates at a maximizing assignment

Both alternatives use the same maximizing index and the same
normalization of the diagonal contribution. Only the terminal
alternative needs a count of scalar elements. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open RationalClearedSums (weights)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (multiplier empty)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerExtension (peak)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selected (T : OrbitTests n) (U : PTm 2) (G H A N m s b y : PTm n) :=
  peak (weights (orbitTerm U)) T.fixer T.rank T.lastIndex N b T.level
    (weightData U G H A N m s y) T.fixerArg

def scalarCount (T : OrbitTests n) (N s v b i : PTm n) :=
  let P := multiplier T.rank b T.level T.fixerArg i v
  le (num 4*P*total T.fixer T.scalar N (pairT i T.fixerArg) T.testArg) (N*s)

def links (T : OrbitTests n) (U inv : PTm 2) (G H A N m s v b y u C Q I t : PTm n)
    (terminal : Fm PTm n) :=
  let i := T.selected U G H A N m s b y
  let P := multiplier T.rank b T.level T.fixerArg i v
  let z := pairT i T.fixerArg
  (terminal ⋏ linkMoments U T.approx T.fixer (remainder T.scalar) G H A N m s y
    T.approxArg z T.testArg P b (num 8) one C Q I t) ⋎
  (linkMoments U T.approx T.fixer (remainder T.closed) G H A N m s y
    T.approxArg z T.testArg P b (pw b (num 4)) (pw b (num 4)+one) C Q I t ⋏
    minorData inv T.fixer T.coset T.rank T.vectorChild T.dualChild T.pairing T.vector T.dual
      T.kernel T.bad T.closed T.lastIndex N T.cosetCount b T.level T.fieldSize T.minorCount
      T.dimension u T.fixerArg i T.testArg)

theorem of_links {T : OrbitTests n} {U inv : PTm 2} {G H A N m s v b y u C Q I t : PTm n}
    {terminal : Fm PTm n}
    (hb : Γ ⊢[PRAAx] le two b)
    (ht : Γ ⊢[PRAAx] le (num 40) t)
    (size : Γ ⊢[PRAAx] le (multiplier T.rank b T.level T.fixerArg
      (T.selected U G H A N m s b y) v*I) (N*(s*s)))
    (start : Γ ⊢[PRAAx] empty T.fixer N T.fixerArg)
    (price : Γ ⊢[PRAAx] terminal ⟶ T.scalarCount N s v b (T.selected U G H A N m s b y))
    (cases : Γ ⊢[PRAAx] T.links U inv G H A N m s v b y u C Q I t terminal) :
    Γ ⊢[PRAAx] T.check U inv G H A N m s v b y u := by
  have pos := le_trans Common.one_le_two hb
  refine .andI start (cases.orE (.orI₁ (.andI (price.wk.impE Prf.hyp0.andE₁) ?_))
    (.orI₂ (.andI ?_ Prf.hyp0.andE₂)))
  · exact approximation_of_links hb.wk (.inr rfl) (charge_identity pos.wk ht.wk size.wk Prf.hyp0.andE₂)
  · exact approximation_of_links hb.wk (.inl rfl) (charge_identity pos.wk ht.wk size.wk Prf.hyp0.andE₁)

#print axioms of_links

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
