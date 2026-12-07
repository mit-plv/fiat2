let all =
  [
    ("provider_registry", Provider_registry_source.run, Provider_registry_target.run);
    ("area_registry", Area_registry_source.run, Area_registry_target.run);
    ("informer_cache", Informer_cache_source.run, Informer_cache_target.run);
    ("marker_grid", Marker_grid_source.run, Marker_grid_target.run);
    ("entity_registry", Entity_registry_source.run, Entity_registry_target.run);
    ("window_store", Window_store_source.run, Window_store_target.run);
    ("delaying_queue", Delaying_queue_source.run, Delaying_queue_target.run);
    ("in_flight_requests", In_flight_requests_source.run, In_flight_requests_target.run);
    ("fuzzy_search", Fuzzy_search_source.run, Fuzzy_search_target.run);
    ("user_search", User_search_source.run, User_search_target.run);
  ]
