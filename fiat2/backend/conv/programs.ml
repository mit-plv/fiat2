let all =
  [
    ("provider_registry", Provider_registry_source.run, Provider_registry_target.run);
    ("area_registry", Area_registry_source.run, Area_registry_target.run);
    ("informer_cache", Informer_cache_source.run, Informer_cache_target.run);
  ]
