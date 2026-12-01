"""Link blueprint declarations to their Lean-reported source locations at HEAD."""
import json
import subprocess
from pathlib import Path


def ProcessOptions(options, document):
    def source_links():
        root = Path(document.userdata['working-dir']).parents[1]
        revision = subprocess.check_output(
            ['git', 'rev-parse', 'HEAD'], cwd=root, text=True
        ).strip()
        locations = json.loads((root / 'blueprint/source-links.json').read_text())
        repository = document.userdata['project_github']
        for graph in document.userdata['dep_graph']['graphs'].values():
            for node in graph.nodes:
                links = []
                for name in node.userdata.get('leandecls', []):
                    location = locations[name]
                    path, line = location['path'], location['line']
                    if not (root / path).is_file():
                        raise ValueError(f'Missing Lean source for {name}: {path}')
                    links.append((name, f'{repository}/blob/{revision}/{path}#L{line}'))
                node.userdata['lean_urls'] = links
    document.addPostParseCallbacks(160, source_links)
