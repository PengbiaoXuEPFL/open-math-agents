import OMAStatements.S_mo_358276

namespace GeometricArgument

open OMA.S_mo_358276 Set

theorem uncut_one (n : ℕ) : uncutInterior n 1 = openCube n 1 := by
  ext x
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro p hb _ hspan
  rw [Set.range_unique, AffineSubspace.mem_affineSpan_singleton] at hspan
  subst x
  obtain ⟨a, ha, i, hi⟩ := hb default
  have hi' : 0 < p default i ∧ p default i < (n : ℝ) := h i (mem_univ i)
  rw [(ha i).2] at hi'
  rcases hi with hi | hi
  · simpa [hi] using hi'.1
  · simpa [hi] using hi'.2

theorem count_one (n : ℕ) (hn : 0 < n) : regionCount n 1 = 1 := by
  rw [regionCount, uncut_one]
  have hcv : Convex ℝ (openCube n 1) :=
    convex_pi fun _ _ => convex_Ioo _ _
  have hne : (openCube n 1).Nonempty := by
    refine ⟨fun _ => (n : ℝ) / 2, fun i _ => ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by linarith, by linarith⟩
  let : ConnectedSpace (openCube n 1) :=
    isConnected_iff_connectedSpace.mp ⟨hne, hcv.isPreconnected⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

end GeometricArgument

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358276.main) := by
  intro h
  have hd := h 1 1 le_rfl le_rfl
  rw [GeometricArgument.count_one 1 Nat.one_pos] at hd
  norm_num at hd
