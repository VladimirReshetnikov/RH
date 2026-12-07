import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceMarkingSearch

/-!
# The marking search with the diagram as an open object term

`TerminalFillingSourceMarkingSearch.diagramMarkingSearchResult D d e` is the closed formula saying
that the diagram-only marking search succeeds at the numerals `e` and returns a valid marking with a
passing integral certificate. This module states the same formula before the numerals are
substituted (`searchResult D d`, with `D d : PTm n` arbitrary terms) and proves, in an arbitrary
context, that it follows from explicit bounded witnesses:

* `search_result_of_witness`: a marking `P`, a count, an inverse code `U` and an expansion code `Z`,
  given as terms, each below the bound that the original program computes, with valid marked rows
  and a passing `diagramCertificateBit`;
* `search_result_of_certificate`: a marking and a count given as terms, with the two certificate
  codes bound by the existing object formula `boundedCertificate`;
* `search_result_of_exists`: all four witnesses bound by object-level existential quantifiers
  (`witnessExists D d`).

`search_result_at_numerals` checks that substituting numerals in `searchResult D d` gives exactly
`diagramMarkingSearchResult D d e`.

Nothing here constructs the witnesses. The theorems are implications inside the object calculus:
their hypotheses are the derivations of the bounds, of row validity and of the certificate bit.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSearch

open_ipra
open LeanProofs.IPRA.Foundations
open BoundedPairSearch (limit subst_limit)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid)
open TerminalFillingMarkingBounds
  (markingCountBound subst_markingCountBound markingCodeBound subst_markingCodeBound)
open TerminalFillingMarkingSearch
  (markingSearch subst_markingSearch certificateLimit marking_search_of_witness marking_search_certificate)
open TerminalFillingSearchProgram
  (diagramSearchWithComputedBounds subst_diagramSearchWithComputedBounds
    diagramInverseSearchBound subst_diagramInverseSearchBound
    diagramExpansionSearchBound subst_diagramExpansionSearchBound)
open TerminalFillingSourceMarkingSearch (diagramMarkingSearch diagramMarkingSearchResult)
open TerminalIntegralCertificateSearch (diagram_search_of_witness boundedCertificate diagram_search_of_exists)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit subst_diagramCertificateBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original search-result formula for an open diagram code `D` with `d` columns: the
diagram-only marking search returns below its sentinel, the returned marking has valid rows, and the
integral certificate of the returned marking passes on the witnesses found by the inner search. -/
def searchResult (D d : PTm n) : Fm PTm n :=
  let p := diagramMarkingSearch D d
  let P := fstT p
  let count := sndT p
  let w := diagramSearchWithComputedBounds D P d count
  lt p (limit (markingCodeBound D d) (markingCountBound D d)) ⋏ (markedRowsValid D P d count ⋏
    diagramCertificateBit D P (diagramRadix D d) d count (fstT w) (sndT w) ≐ one)

ipra_subst searchResult [diagramMarkingSearch, subst_lt, subst_limit, subst_markingSearch,
  subst_markingCodeBound, subst_markingCountBound, subst_markedRowsValid,
  subst_diagramSearchWithComputedBounds, subst_diagramCertificateBit, subst_diagramRadix,
  subst_fstT, subst_sndT]

/-- Substituting numerals in the open search-result formula gives the closed formula of
`TerminalFillingSourceMarkingSearch`. -/
theorem search_result_at_numerals {k : ℕ} (D d : PTm k) (e : Fin k → ℕ) :
    (searchResult D d).subst (fun i => num (e i)) = diagramMarkingSearchResult D d e := by
  simp only [searchResult, diagramMarkingSearchResult, Fm.subst_and, Fm.subst_eq, subst_lt, subst_limit,
    subst_markedRowsValid, subst_diagramSearchWithComputedBounds, subst_diagramCertificateBit,
    subst_diagramRadix, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- Explicit bounded witnesses give the original search result, for open inputs and in every
context. The six hypotheses are exactly what the two nested searches test. -/
theorem search_result_of_witness (D d P count U Z : PTm n)
    (hP : Γ ⊢[PRAAx] lt P (markingCodeBound D d))
    (hcount : Γ ⊢[PRAAx] lt count (markingCountBound D d))
    (valid : Γ ⊢[PRAAx] markedRowsValid D P d count)
    (hU : Γ ⊢[PRAAx] lt U (diagramInverseSearchBound D P d count))
    (hZ : Γ ⊢[PRAAx] lt Z (diagramExpansionSearchBound D P d count))
    (pass : Γ ⊢[PRAAx] diagramCertificateBit D P (diagramRadix D d) d count U Z ≐ one) :
    Γ ⊢[PRAAx] searchResult D d := by
  have inner : Γ ⊢[PRAAx] lt (diagramSearchWithComputedBounds D P d count) (certificateLimit D P d count) :=
    diagram_search_of_witness D P (diagramRadix D d) d count _ _ U Z hU hZ pass
  have success := marking_search_of_witness D P d count _ _ hP hcount valid inner
  exact success.andI (marking_search_certificate D d _ _ success).andE₂.andE₂

/-- The same conclusion from a marking given as a term and the existing bounded existential
statement `TerminalIntegralCertificateSearch.boundedCertificate` for its two certificate codes, at
the bounds computed by the original program. -/
theorem search_result_of_certificate (D d P count : PTm n)
    (hP : Γ ⊢[PRAAx] lt P (markingCodeBound D d))
    (hcount : Γ ⊢[PRAAx] lt count (markingCountBound D d))
    (valid : Γ ⊢[PRAAx] markedRowsValid D P d count)
    (cert : Γ ⊢[PRAAx] boundedCertificate D P (diagramRadix D d) d count
      (diagramInverseSearchBound D P d count) (diagramExpansionSearchBound D P d count)) :
    Γ ⊢[PRAAx] searchResult D d := by
  have inner : Γ ⊢[PRAAx] lt (diagramSearchWithComputedBounds D P d count) (certificateLimit D P d count) :=
    diagram_search_of_exists D P (diagramRadix D d) d count _ _ cert
  have success := marking_search_of_witness D P d count _ _ hP hcount valid inner
  exact success.andI (marking_search_certificate D d _ _ success).andE₂.andE₂

/-- The body of `witnessExists`, for a marking `P`, a count, an inverse code `U` and an expansion
code `Z`. -/
def witnessBody (D d P count U Z : PTm n) : Fm PTm n :=
  lt P (markingCodeBound D d) ⋏ (lt count (markingCountBound D d) ⋏ (markedRowsValid D P d count ⋏
    (lt U (diagramInverseSearchBound D P d count) ⋏ (lt Z (diagramExpansionSearchBound D P d count) ⋏
      diagramCertificateBit D P (diagramRadix D d) d count U Z ≐ one))))

ipra_subst witnessBody [subst_lt, subst_markingCodeBound, subst_markingCountBound, subst_markedRowsValid,
  subst_diagramInverseSearchBound, subst_diagramExpansionSearchBound, subst_diagramCertificateBit,
  subst_diagramRadix]

def expansionExists (D d P count U : PTm n) : Fm PTm n :=
  .ex (witnessBody (Syn.shift D) (Syn.shift d) (Syn.shift P) (Syn.shift count) (Syn.shift U) (var 0))

def inverseExists (D d P count : PTm n) : Fm PTm n :=
  .ex (expansionExists (Syn.shift D) (Syn.shift d) (Syn.shift P) (Syn.shift count) (var 0))

def countExists (D d P : PTm n) : Fm PTm n :=
  .ex (inverseExists (Syn.shift D) (Syn.shift d) (Syn.shift P) (var 0))

ipra_subst expansionExists [Syn.subst_shift, Syn.shift_subst, subst_witnessBody]
ipra_subst inverseExists [Syn.subst_shift, Syn.shift_subst, subst_expansionExists]
ipra_subst countExists [Syn.subst_shift, Syn.shift_subst, subst_inverseExists]

/-- There are a marking, a count, an inverse code and an expansion code, each below the bound
computed by the original program, with valid marked rows and a passing integral certificate. The
four existential quantifiers are object-level, in the order marking, count, inverse code, expansion
code; under them the body is `witnessBody` at the shifted inputs. -/
def witnessExists (D d : PTm n) : Fm PTm n :=
  .ex (countExists (Syn.shift D) (Syn.shift d) (var 0))

ipra_subst witnessExists [Syn.subst_shift, Syn.shift_subst, subst_countExists]

/-- Witness terms prove the existential statement. -/
theorem witness_exists_of_witness (D d P count U Z : PTm n)
    (h : Γ ⊢[PRAAx] witnessBody D d P count U Z) : Γ ⊢[PRAAx] witnessExists D d := by
  have hZ : Γ ⊢[PRAAx] expansionExists D d P count U := by
    refine .exI Z ?_
    simpa only [subst_witnessBody, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h
  have hU : Γ ⊢[PRAAx] inverseExists D d P count := by
    refine .exI U ?_
    simpa only [subst_expansionExists, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hZ
  have hcount : Γ ⊢[PRAAx] countExists D d P := by
    refine .exI count ?_
    simpa only [subst_inverseExists, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hU
  refine .exI P ?_
  simpa only [subst_countExists, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hcount

private theorem result_of_expansion (D d P count U : PTm n)
    (h : Γ ⊢[PRAAx] expansionExists D d P count U) : Γ ⊢[PRAAx] searchResult D d := by
  refine .exE h ?_
  have body : witnessBody (Syn.shift D) (Syn.shift d) (Syn.shift P) (Syn.shift count) (Syn.shift U) (var 0) ::
      Γ.map Fm.shift ⊢[PRAAx]
      witnessBody (Syn.shift D) (Syn.shift d) (Syn.shift P) (Syn.shift count) (Syn.shift U) (var 0) := Prf.hyp0
  simpa only [Fm.shift, Syn.shift, subst_searchResult] using
    search_result_of_witness _ _ _ _ _ _ body.andE₁ body.andE₂.andE₁ body.andE₂.andE₂.andE₁
      body.andE₂.andE₂.andE₂.andE₁ body.andE₂.andE₂.andE₂.andE₂.andE₁ body.andE₂.andE₂.andE₂.andE₂.andE₂

private theorem result_of_inverse (D d P count : PTm n)
    (h : Γ ⊢[PRAAx] inverseExists D d P count) : Γ ⊢[PRAAx] searchResult D d := by
  refine .exE h ?_
  simpa only [Fm.shift, Syn.shift, subst_searchResult] using
    result_of_expansion (Γ := expansionExists (Syn.shift D) (Syn.shift d) (Syn.shift P) (Syn.shift count) (var 0) ::
      Γ.map Fm.shift) (Syn.shift D) (Syn.shift d) (Syn.shift P) (Syn.shift count) (var 0) Prf.hyp0

private theorem result_of_count (D d P : PTm n)
    (h : Γ ⊢[PRAAx] countExists D d P) : Γ ⊢[PRAAx] searchResult D d := by
  refine .exE h ?_
  simpa only [Fm.shift, Syn.shift, subst_searchResult] using
    result_of_inverse (Γ := inverseExists (Syn.shift D) (Syn.shift d) (Syn.shift P) (var 0) ::
      Γ.map Fm.shift) (Syn.shift D) (Syn.shift d) (Syn.shift P) (var 0) Prf.hyp0

/-- Bounded existence of the witnesses gives the original search result. -/
theorem search_result_of_exists (D d : PTm n) (h : Γ ⊢[PRAAx] witnessExists D d) :
    Γ ⊢[PRAAx] searchResult D d := by
  refine .exE h ?_
  simpa only [Fm.shift, Syn.shift, subst_searchResult] using
    result_of_count (Γ := countExists (Syn.shift D) (Syn.shift d) (var 0) :: Γ.map Fm.shift)
      (Syn.shift D) (Syn.shift d) (var 0) Prf.hyp0

/-- The reduction closed over all inputs: one derivation with the diagram code and its column
count universally quantified in the object language. -/
theorem search_result_of_exists_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (witnessExists (var 0) (var 1) ⟶ searchResult (var 0) (var 1)) :=
  closeUniv 2 (.impI (search_result_of_exists _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSearch
