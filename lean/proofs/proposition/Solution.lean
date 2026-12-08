import Target

private def edges : Finset (Fin 10 × Fin 10) :=
  {(0, 1), (0, 5), (0, 9), (1, 7), (2, 6), (2, 7), (2, 8),
   (3, 6), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8)}

private def counterGraph : SimpleGraph (Fin 10) where
  Adj i j := (i, j) ∈ edges ∨ (j, i) ∈ edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide +kernel⟩

private instance : DecidableRel counterGraph.Adj :=
  inferInstanceAs (DecidableRel (fun i j => (i, j) ∈ edges ∨ (j, i) ∈ edges))

private def selected : Finset (Fin 10) := {0, 2, 3, 4, 5, 6, 7, 8}

/-- The possible centers and their three-element leaf sets can be searched in
the extension of `S` by the outside vertex. -/
private def formsBySearch (S : Finset (Fin 10)) : Prop :=
  ∀ v ∈ Finset.univ \ S, ∃ c ∈ insert v S,
    ∃ L ∈ ((insert v S).filter (counterGraph.Adj c)).powersetCard 3, v ∈ insert c L

private instance (S : Finset (Fin 10)) : Decidable (formsBySearch S) := by
  unfold formsBySearch
  infer_instance

private theorem forms_iff (S : Finset (Fin 10)) :
    Sahbi73.IsThreeStarForming counterGraph S ↔ formsBySearch S := by
  constructor
  · intro h v hv
    obtain ⟨c, L, hcard, _, hvertices, hedges, hcontains⟩ :=
      h v (Finset.mem_sdiff.mp hv).2
    refine ⟨c, hvertices (Finset.mem_insert_self _ _), L, ?_, hcontains⟩
    exact Finset.mem_powersetCard.mpr
      ⟨fun x hx => Finset.mem_filter.mpr ⟨hvertices (Finset.mem_insert_of_mem hx), hedges x hx⟩,
        hcard⟩
  · intro h v hv
    obtain ⟨c, hc, L, hL, hcontains⟩ := h v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
    obtain ⟨hleaves, hcard⟩ := Finset.mem_powersetCard.mp hL
    have hadj (x : Fin 10) (hx : x ∈ L) : counterGraph.Adj c x :=
      (Finset.mem_filter.mp (hleaves hx)).2
    refine ⟨c, L, hcard, fun hcL => counterGraph.irrefl (hadj c hcL), ?_, hadj, hcontains⟩
    exact Finset.insert_subset_iff.mpr ⟨hc, fun x hx => (Finset.mem_filter.mp (hleaves hx)).1⟩

private theorem forms_mono {T S : Finset (Fin 10)} (hTS : T ⊆ S)
    (hT : Sahbi73.IsThreeStarForming counterGraph T) :
    Sahbi73.IsThreeStarForming counterGraph S := by
  intro v hv
  obtain ⟨c, L, hcard, hcenter, hvertices, hedges, hcontains⟩ := hT v (fun h => hv (hTS h))
  exact ⟨c, L, hcard, hcenter, hvertices.trans (Finset.insert_subset_insert _ hTS),
    hedges, hcontains⟩

private theorem selected_minimal : Sahbi73.IsMinimalThreeStarForming counterGraph selected := by
  have hforms : formsBySearch selected := by decide +kernel
  have herase : ∀ a ∈ selected, ¬ formsBySearch (selected.erase a) := by decide +kernel
  refine ⟨(forms_iff _).mpr hforms, ?_⟩
  intro T hT hformsT
  obtain ⟨a, ha, haT⟩ := Finset.exists_of_ssubset hT
  exact herase a ha ((forms_iff _).mp
    (forms_mono (Finset.subset_erase.mpr ⟨hT.subset, haT⟩) hformsT))

private theorem beta_upper : Sahbi73.betaThree counterGraph ≤ 7 := by
  have h8 : ∀ T ∈ (Finset.univ : Finset (Fin 10)).powersetCard 8,
      ¬ Sahbi73.IsThreeIndependent counterGraph T := by decide +kernel
  unfold Sahbi73.betaThree
  apply Finset.sup_le
  intro I hI
  have hIndependent := (Finset.mem_filter.mp hI).2
  by_contra hcard
  obtain ⟨T, hTI, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 8 ≤ I.card)
  apply h8 T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩)
  intro v hv
  exact lt_of_le_of_lt
    (Finset.card_le_card (Finset.filter_subset_filter (counterGraph.Adj v) hTI))
    (hIndependent v (hTI hv))

private theorem sf_lower : 8 ≤ Sahbi73.sfThree counterGraph := by
  classical
  unfold Sahbi73.sfThree
  have hmem : selected ∈ Finset.univ.powerset.filter
      (Sahbi73.IsMinimalThreeStarForming counterGraph) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), selected_minimal⟩
  have hcard : selected.card = 8 := by decide +kernel
  exact hcard ▸ Finset.le_sup (f := Finset.card) hmem

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  have htriangleFree : counterGraph.CliqueFree 3 :=
    SimpleGraph.cliqueFinset_eq_empty_iff.mp (by decide +kernel)
  intro h
  have heq := h 10 counterGraph htriangleFree
  have := beta_upper
  have := sf_lower
  omega
